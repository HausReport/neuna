[CmdletBinding()]
param(
    [ValidateSet('draft','publication','clean')]
    [string]$Mode = 'draft'
)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    $indexes = @('main','notation','declarations')
    if ($Mode -eq 'clean') {
        $products = @('aux','bbl','bcf','blg','fdb_latexmk','fls','lof','log','lol',
            'lot','ntd','out','pdf','run.xml','synctex.gz','toc','synctex(busy)') |
            ForEach-Object { "main.$_" }
        foreach ($name in $indexes) {
            $products += @("$name.idx","$name.ilg","$name.ind")
        }
        foreach ($file in $products) {
            if (Test-Path -LiteralPath $file -PathType Leaf) { Remove-Item -LiteralPath $file }
        }
        return
    }
    function Invoke-BookTool([string]$Tool, [string[]]$Arguments) {
        Write-Host "Running $Tool $Arguments"
        & $Tool @Arguments
        if ($LASTEXITCODE -ne 0) { throw "$Tool failed with exit code $LASTEXITCODE" }
    }
    function Invoke-BookPass {
        $source = '\def\BookMode{' + $Mode.ToLowerInvariant() + '}\input{main.tex}'
        Invoke-BookTool 'lualatex' @('-no-shell-escape','-synctex=1','-halt-on-error',
            '-interaction=nonstopmode','-file-line-error','-jobname=main',$source)
    }
    function Update-BookIndexes {
        foreach ($name in $indexes) { Invoke-BookTool 'makeindex' @("$name.idx") }
    }
    Invoke-BookPass
    Invoke-BookTool 'biber' @('main')
    Invoke-BookPass
    Update-BookIndexes
    Invoke-BookPass
    Update-BookIndexes
    Invoke-BookPass
    if (Select-String -LiteralPath main.log -Quiet -Pattern 'Rerun to get|Please rerun LaTeX') {
        Invoke-BookPass
    }
    if (Select-String -LiteralPath main.log -Quiet -Pattern 'Missing character:|undefined references|undefined citations|Please \(re\)run Biber|Rerun to get') {
        throw 'Unresolved diagnostics in main.log'
    }
    Write-Host "Built main.pdf ($Mode)"
} finally {
    Pop-Location
}
