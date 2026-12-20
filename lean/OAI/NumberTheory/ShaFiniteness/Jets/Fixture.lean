module
public import OAI.NumberTheory.ShaFiniteness.Jets.Clearance
public import OAI.NumberTheory.ShaFiniteness.Jets.Packet

/-! ## A grid and a base point for the poles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

structure Fixture (A : Arena E u K) (d : ℕ) where
  dvd : d ∣ u.D
  b : Pt
  mem : b ∈ Defined E K
  tors : IsOfFinAddOrder b
  avoid : A.Avoid b

namespace Fixture

variable {A : Arena E u K} {d j : ℕ} (F : Fixture A d) {P : Pt}

include F in
lemma dyad : Dyad d := (Dyad.D _).of_dvd F.dvd

include F in
lemma grid_le : grid d ≤ Defined E K := (grid_mono F.dvd).trans A.grid_le

structure Site (P : Pt) : Prop where
  point : P ∈ Defined E K
  avoids : A.Avoid (F.b + d • P)

lemma zero : F.Site 0 := ⟨zero_mem _, by simpa using F.avoid⟩

lemma site_grid (hp : P ∈ grid u.D) : F.Site P :=
  ⟨A.grid_le hp, F.avoid.grid (Dyad.D u) (nsmul_mem hp _)⟩

variable [NeZero d]

def packet (hj : Dyad j) : Packet E d j :=
  ⟨F.b, (F.avoid.dyad (hj.mul F.dyad)).ne⟩

lemma based (hj : Dyad j) : (F.packet hj).Based K :=
  ⟨F.mem,F.grid_le⟩

lemma Site.safe {F : Fixture A d} (hp : F.Site P) (hj : Dyad j) :
    (F.packet hj).Safe P := (hp.avoids.dyad (hj.mul F.dyad)).ne

end Fixture

def reference (A : Arena E u K) {d} (hd : d ∣ u.D) : Fixture A d :=
  ⟨hd, A.b15, A.b15_mem, addOrderOf_pos_iff.mp (by rw [A.b15_order]; decide),
    A.avoid_fifteen⟩

end OAI.NumberTheory.ShaFiniteness.Jets
