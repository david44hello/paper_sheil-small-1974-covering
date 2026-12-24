/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Sheil.Defs.Basic

/-!
# The other example polynomials

The polynomials of Section 1, Figure 1 and Figure 2, and four polynomials that separate the classes.
-/

@[expose] public section

namespace Sheil

open Polynomial

/-- `1 + 3iz + z^2` (Section 1). -/
noncomputable def polyThreeI : ℂ[X] := 1 + C (3 * Complex.I) * X + X ^ 2

/-- `1 + 4z + z^2` (Section 1 and Figure 2). -/
noncomputable def polyFour : ℂ[X] := 1 + C 4 * X + X ^ 2

/-- `(1 + z)^2` (Figure 2). -/
noncomputable def polyCardioid : ℂ[X] := (1 + X) ^ 2

/-- `1 + z + 5z^2 + z^3 + z^4` (Figure 1). -/
noncomputable def polyFive : ℂ[X] := 1 + X + C 5 * X ^ 2 + X ^ 3 + X ^ 4

/-- `1 + z^2`, a polynomial in all three classes of `fig1_regions`. -/
noncomputable def polyOnePlusSq : ℂ[X] := 1 + X ^ 2

/-- `z - i`: all zeros are on the unit circle, but not `a_{n-k} = ±a_k`. -/
noncomputable def polyXSubI : ℂ[X] := X - C Complex.I

/-- `z^2 - (5/2) i z - 1 = (z - 2i)(z - i/2)`: self-inversive, and in no other class of `fig1_regions`. -/
noncomputable def polySelfInvOnly : ℂ[X] := X ^ 2 - C (5 / 2 * Complex.I) * X - 1

/-- `1 + z + i z^2`: it satisfies only condition (4). -/
noncomputable def polyMirrorOnly : ℂ[X] := 1 + X + C Complex.I * X ^ 2

end Sheil
