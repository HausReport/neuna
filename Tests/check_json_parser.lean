/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public import Lean.Data.Json
public import Lean.Data.Json.Parser

/-! Runtime probes of the pinned JSON parser. -/

@[expose] public section

-- Runtime probes of the pinned toolchain, not mathematical proof claims.
open Lean

def inputs : List String := [
  "{\"version\":1,\"version\":2}",
  "{\"original\":{\"code\":\"[]\",\"code\":\"[]\"}}",
  "{\"path\":1,\"\\u0070ath\":2}",
  "NaN", "Infinity", "-Infinity", "1 trailing",
  "{\"unknown\":0}",
  "[{\"path\":\"A\"},{\"path\":\"A\"}]",
  "1", "1.0", "1e0", "1.0e1", "10", "true"]

def describe (s : String) : String :=
  match Json.parse s with
  | .error message => "REJECT: " ++ message
  | .ok (.num n) => s!"NUMBER: mantissa={n.mantissa}, exponent={n.exponent}"
  | .ok j => "ACCEPT: " ++ j.compress

#eval inputs.map (fun s => (s, describe s))

def rejected (s : String) : Bool :=
  match Json.parse s with
  | .error _ => true
  | .ok _ => false

-- Regression checks for parser behavior, evaluated in this pinned toolchain.
#guard (inputs.take 7).all rejected
#guard !(rejected "{\"unknown\":0}")
#guard !(rejected "[{\"path\":\"A\"},{\"path\":\"A\"}]")
#guard describe "1" == describe "1e0"
#guard describe "10" == describe "1.0e1"
