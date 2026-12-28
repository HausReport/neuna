/-
Copyright (c) 2026 T.J. Willis. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: T.J. Willis
-/
module

public meta import Neuna.Representations.Trace.CodeIO

/-!
# Golden traces for the trace code parser

Every trace emitted by `book/code/r3_trace_codes.py` must survive parse then print
unchanged.  These are the sixteen leaf states of each braid word; two carry a retained
circle. Generated from the harness output, not typed by hand. The identifier suffixes
use the fixed cyclic-port convention: A = adjacentB (through), B = adjacentA (cup-cap).
The harness calls those geometric tiles I and E, respectively; the literal codes are unchanged.
-/

@[expose] public section

namespace Tests.TraceCode

open Neuna.Representations


-- sigma1 sigma2 sigma1

def sig1AAA : String := "[[a 1:n0s0 3:n0s0 f],[b 1:n1s1 2:n0s0 3:n1s1 e],[c 2:n1s1 d]]"

#guard (parseTraceCode sig1AAA).map printTraceCode = .ok sig1AAA

def sig1BAA : String := "[[a *1:n0n1 b],[c 2:n1s1 d],[e 3:n1s1 2:n0s0 *1:s0s1 3:n0s0 f]]"

#guard (parseTraceCode sig1BAA).map printTraceCode = .ok sig1BAA

def sig1ABA : String := "[[a 1:n0s0 3:n0s0 f],[b 1:n1s1 *2:n0n1 c],[d *2:s0s1 3:n1s1 e]]"

#guard (parseTraceCode sig1ABA).map printTraceCode = .ok sig1ABA

def sig1AAB : String := "[[a 1:n0s0 *3:n0n1 2:n0s0 1:n1s1 b],[c 2:n1s1 d],[e *3:s0s1 f]]"

#guard (parseTraceCode sig1AAB).map printTraceCode = .ok sig1AAB

def sig1BBA : String := "[[a *1:n0n1 b],[c *2:n0n1 *1:s0s1 3:n0s0 f],[d *2:s0s1 3:n1s1 e]]"

#guard (parseTraceCode sig1BBA).map printTraceCode = .ok sig1BBA

def sig1BAB : String := "[[*1:s0s1 2:n0s0 *3:n0n1],[a *1:n0n1 b],[c 2:n1s1 d],[e *3:s0s1 f]]"

#guard (parseTraceCode sig1BAB).map printTraceCode = .ok sig1BAB

def sig1ABB : String := "[[a 1:n0s0 *3:n0n1 *2:s0s1 d],[b 1:n1s1 *2:n0n1 c],[e *3:s0s1 f]]"

#guard (parseTraceCode sig1ABB).map printTraceCode = .ok sig1ABB

def sig1BBB : String := "[[a *1:n0n1 b],[c *2:n0n1 *1:s0s1 *3:n0n1 *2:s0s1 d],[e *3:s0s1 f]]"

#guard (parseTraceCode sig1BBB).map printTraceCode = .ok sig1BBB


-- sigma2 sigma1 sigma2

def sig2AAA : String := "[[a 2:n0s0 f],[b 1:n0s0 2:n1s1 3:n0s0 e],[c 1:n1s1 3:n1s1 d]]"

#guard (parseTraceCode sig2AAA).map printTraceCode = .ok sig2AAA

def sig2BAA : String := "[[a 2:n0s0 f],[b *1:n0n1 c],[d 3:n1s1 *1:s0s1 2:n1s1 3:n0s0 e]]"

#guard (parseTraceCode sig2BAA).map printTraceCode = .ok sig2BAA

def sig2ABA : String := "[[a *2:n0n1 1:n0s0 b],[c 1:n1s1 3:n1s1 d],[e 3:n0s0 *2:s0s1 f]]"

#guard (parseTraceCode sig2ABA).map printTraceCode = .ok sig2ABA

def sig2AAB : String := "[[a 2:n0s0 f],[b 1:n0s0 2:n1s1 *3:n0n1 1:n1s1 c],[d *3:s0s1 e]]"

#guard (parseTraceCode sig2AAB).map printTraceCode = .ok sig2AAB

def sig2BBA : String := "[[a *2:n0n1 *1:s0s1 3:n1s1 d],[b *1:n0n1 c],[e 3:n0s0 *2:s0s1 f]]"

#guard (parseTraceCode sig2BBA).map printTraceCode = .ok sig2BBA

def sig2BAB : String := "[[*1:s0s1 *3:n0n1 2:n1s1],[a 2:n0s0 f],[b *1:n0n1 c],[d *3:s0s1 e]]"

#guard (parseTraceCode sig2BAB).map printTraceCode = .ok sig2BAB

def sig2ABB : String := "[[a *2:n0n1 1:n0s0 b],[c 1:n1s1 *3:n0n1 *2:s0s1 f],[d *3:s0s1 e]]"

#guard (parseTraceCode sig2ABB).map printTraceCode = .ok sig2ABB

def sig2BBB : String := "[[a *2:n0n1 *1:s0s1 *3:n0n1 *2:s0s1 f],[b *1:n0n1 c],[d *3:s0s1 e]]"

#guard (parseTraceCode sig2BBB).map printTraceCode = .ok sig2BBB


-- Non-canonical input is accepted and normalised.

-- Port names in the other order spell the same joint.
#guard (parseTraceCode "[[a 1:s0n0 b]]").map printTraceCode = .ok "[[a 1:n0s0 b]]"

-- Unsorted words come back sorted.
#guard (parseTraceCode "[[b 1:n0s0 a],[a 2:n1s1 b]]").map printTraceCode =
  .ok "[[a 2:n1s1 b],[b 1:n0s0 a]]"

-- Surrounding whitespace is ignored.
#guard (parseTraceCode "  [[a 1:n0s0 b]]\n\n").map printTraceCode = .ok "[[a 1:n0s0 b]]"

-- Boundary labels may carry a digit suffix.
#guard (parseTraceCode "[[a1 1:n0s0 b7]]").map printTraceCode = .ok "[[a1 1:n0s0 b7]]"

-- A word with no joints.
#guard (parseTraceCode "[[a b]]").map printTraceCode = .ok "[[a b]]"

-- The envelope, shared with the tangle code: an empty code, and a bare closed word.
#guard (parseTraceCode "[]").map printTraceCode = .ok "[]"
#guard (parseTraceCode "[[]]").map printTraceCode = .ok "[[]]"

-- An end may carry a prime, as a tangle code's end may.
#guard (parseTraceCode "[[a' 1:n0s0 b']]").map printTraceCode = .ok "[[a' 1:n0s0 b']]"

-- Multi-digit crossing labels.
#guard (parseTraceCode "[[a 12:n0s0 b]]").map printTraceCode = .ok "[[a 12:n0s0 b]]"

-- Rejections.

-- The opposite pair is a passage, not a joint.
#guard ((parseTraceCode "[[a 1:n0s1 b]]").isOk) = false

-- One end only, or an extra token where a joint belongs.
#guard ((parseTraceCode "[[a 1:n0s0]]").isOk) = false
#guard ((parseTraceCode "[[a b c]]").isOk) = false

-- Unknown port name.
#guard ((parseTraceCode "[[a 1:n2s0 b]]").isOk) = false

-- Crossing labels are positive, with no leading zeros.
#guard ((parseTraceCode "[[a 0:n0s0 b]]").isOk) = false
#guard ((parseTraceCode "[[a 01:n0s0 b]]").isOk) = false

-- Boundary labels start with a lowercase letter.
#guard ((parseTraceCode "[[A 1:n0s0 b]]").isOk) = false
#guard ((parseTraceCode "[[a! 1:n0s0 b]]").isOk) = false

-- The envelope is required: a word is bracketed, and the code is bracketed twice.
#guard ((parseTraceCode "a 1:n0s0 b").isOk) = false
#guard ((parseTraceCode "[a 1:n0s0 b]").isOk) = false
#guard ((parseTraceCode "[[a 1:n0s0 b]").isOk) = false
#guard ((parseTraceCode "[[a 1:n0s0 b]]junk").isOk) = false

end Tests.TraceCode
