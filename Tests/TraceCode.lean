/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public meta import Neuna.Representations.TraceCodeIO

/-!
# Golden traces for the trace code parser

Every trace emitted by `book/code/r3_trace_codes.py` must survive parse then print
unchanged.  These are the sixteen leaf states of each braid word; two carry a retained
circle.  Generated from the harness output, not typed by hand.
-/

@[expose] public section

namespace Tests.TraceCode

open Neuna.Representations


-- sigma1 sigma2 sigma1

def sig1BBB : String :=
  "a 1:n0s0 3:n0s0 - f\n" ++
  "b 1:n1s1 2:n0s0 3:n1s1 - e\n" ++
  "c 2:n1s1 - d"

#guard (parseTraceCode sig1BBB).map printTraceCode = .ok sig1BBB

def sig1ABB : String :=
  "a *1:n0n1 - b\n" ++
  "c 2:n1s1 - d\n" ++
  "e 3:n1s1 2:n0s0 *1:s0s1 3:n0s0 - f"

#guard (parseTraceCode sig1ABB).map printTraceCode = .ok sig1ABB

def sig1BAB : String :=
  "a 1:n0s0 3:n0s0 - f\n" ++
  "b 1:n1s1 *2:n0n1 - c\n" ++
  "d *2:s0s1 3:n1s1 - e"

#guard (parseTraceCode sig1BAB).map printTraceCode = .ok sig1BAB

def sig1BBA : String :=
  "a 1:n0s0 *3:n0n1 2:n0s0 1:n1s1 - b\n" ++
  "c 2:n1s1 - d\n" ++
  "e *3:s0s1 - f"

#guard (parseTraceCode sig1BBA).map printTraceCode = .ok sig1BBA

def sig1AAB : String :=
  "a *1:n0n1 - b\n" ++
  "c *2:n0n1 *1:s0s1 3:n0s0 - f\n" ++
  "d *2:s0s1 3:n1s1 - e"

#guard (parseTraceCode sig1AAB).map printTraceCode = .ok sig1AAB

def sig1ABA : String :=
  "(circle) *1:s0s1 2:n0s0 *3:n0n1\n" ++
  "a *1:n0n1 - b\n" ++
  "c 2:n1s1 - d\n" ++
  "e *3:s0s1 - f"

#guard (parseTraceCode sig1ABA).map printTraceCode = .ok sig1ABA

def sig1BAA : String :=
  "a 1:n0s0 *3:n0n1 *2:s0s1 - d\n" ++
  "b 1:n1s1 *2:n0n1 - c\n" ++
  "e *3:s0s1 - f"

#guard (parseTraceCode sig1BAA).map printTraceCode = .ok sig1BAA

def sig1AAA : String :=
  "a *1:n0n1 - b\n" ++
  "c *2:n0n1 *1:s0s1 *3:n0n1 *2:s0s1 - d\n" ++
  "e *3:s0s1 - f"

#guard (parseTraceCode sig1AAA).map printTraceCode = .ok sig1AAA


-- sigma2 sigma1 sigma2

def sig2BBB : String :=
  "a 2:n0s0 - f\n" ++
  "b 1:n0s0 2:n1s1 3:n0s0 - e\n" ++
  "c 1:n1s1 3:n1s1 - d"

#guard (parseTraceCode sig2BBB).map printTraceCode = .ok sig2BBB

def sig2ABB : String :=
  "a 2:n0s0 - f\n" ++
  "b *1:n0n1 - c\n" ++
  "d 3:n1s1 *1:s0s1 2:n1s1 3:n0s0 - e"

#guard (parseTraceCode sig2ABB).map printTraceCode = .ok sig2ABB

def sig2BAB : String :=
  "a *2:n0n1 1:n0s0 - b\n" ++
  "c 1:n1s1 3:n1s1 - d\n" ++
  "e 3:n0s0 *2:s0s1 - f"

#guard (parseTraceCode sig2BAB).map printTraceCode = .ok sig2BAB

def sig2BBA : String :=
  "a 2:n0s0 - f\n" ++
  "b 1:n0s0 2:n1s1 *3:n0n1 1:n1s1 - c\n" ++
  "d *3:s0s1 - e"

#guard (parseTraceCode sig2BBA).map printTraceCode = .ok sig2BBA

def sig2AAB : String :=
  "a *2:n0n1 *1:s0s1 3:n1s1 - d\n" ++
  "b *1:n0n1 - c\n" ++
  "e 3:n0s0 *2:s0s1 - f"

#guard (parseTraceCode sig2AAB).map printTraceCode = .ok sig2AAB

def sig2ABA : String :=
  "(circle) *1:s0s1 *3:n0n1 2:n1s1\n" ++
  "a 2:n0s0 - f\n" ++
  "b *1:n0n1 - c\n" ++
  "d *3:s0s1 - e"

#guard (parseTraceCode sig2ABA).map printTraceCode = .ok sig2ABA

def sig2BAA : String :=
  "a *2:n0n1 1:n0s0 - b\n" ++
  "c 1:n1s1 *3:n0n1 *2:s0s1 - f\n" ++
  "d *3:s0s1 - e"

#guard (parseTraceCode sig2BAA).map printTraceCode = .ok sig2BAA

def sig2AAA : String :=
  "a *2:n0n1 *1:s0s1 *3:n0n1 *2:s0s1 - f\n" ++
  "b *1:n0n1 - c\n" ++
  "d *3:s0s1 - e"

#guard (parseTraceCode sig2AAA).map printTraceCode = .ok sig2AAA


-- Non-canonical input is accepted and normalised.

-- Port names in the other order spell the same joint.
#guard (parseTraceCode "a 1:s0n0 - b").map printTraceCode = .ok "a 1:n0s0 - b"

-- Unsorted lines come back sorted.
#guard (parseTraceCode "b 1:n0s0 - a\na 2:n1s1 - b").map printTraceCode =
  .ok "a 2:n1s1 - b\nb 1:n0s0 - a"

-- Blank lines and a trailing newline are ignored.
#guard (parseTraceCode "a 1:n0s0 - b\n\n").map printTraceCode = .ok "a 1:n0s0 - b"

-- Boundary labels may carry a digit suffix.
#guard (parseTraceCode "a1 1:n0s0 - b7").map printTraceCode = .ok "a1 1:n0s0 - b7"

-- A word with no joints.
#guard (parseTraceCode "a - b").map printTraceCode = .ok "a - b"
#guard (parseTraceCode "(circle)").map printTraceCode = .ok "(circle)"

-- Multi-digit crossing labels.
#guard (parseTraceCode "a 12:n0s0 - b").map printTraceCode = .ok "a 12:n0s0 - b"

-- Rejections.

-- The opposite pair is a passage, not a joint.
#guard ((parseTraceCode "a 1:n0s1 - b").isOk) = false

-- Missing or doubled closing label.
#guard ((parseTraceCode "a 1:n0s0 -").isOk) = false
#guard ((parseTraceCode "a - b c").isOk) = false

-- Unknown port name.
#guard ((parseTraceCode "a 1:n2s0 - b").isOk) = false

-- Crossing labels are positive, with no leading zeros.
#guard ((parseTraceCode "a 0:n0s0 - b").isOk) = false
#guard ((parseTraceCode "a 01:n0s0 - b").isOk) = false

-- Boundary labels start with a lowercase letter.
#guard ((parseTraceCode "A 1:n0s0 - b").isOk) = false
#guard ((parseTraceCode "a! 1:n0s0 - b").isOk) = false

end Tests.TraceCode
