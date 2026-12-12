module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineGood
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Construction

/-! # Operations on affinely reachable systems
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell Groups

local notation "s" => algebraMap ℚ ℂ
local notation "τ" => GSys.tate s
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {Y : GSys s m} {Z : GSys s n} {A B : SchFT ℚ} {d e i j t u : ℤ}

namespace Inside

lemma basis (hy : Inside Y A i t) (b : (single A).BBasis s i n) :
    Y.Subquotient (((single A).gsys s i b).tateTwist τ t) := by
  obtain ⟨_,_,_,b',h⟩ := hy
  exact h.trans ((isomorphic_gsys_basis s b' b).subquotient.tateTwist τ t)

lemma subquot (hy : Inside Y A i t) (h : Z.Subquotient Y) : Inside Z A i t := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  exact ⟨_,_,_,b,h.trans hb⟩

lemma twist (hy : Inside Y A i t) (a : ℤ) : Inside (Y.tateTwist τ a) A i (t+a) := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  refine ⟨_,inferInstance,inferInstance,b,?_⟩
  rw [RSys.tateTwist_add]
  exact hb.tateTwist τ a

lemma self (b : (single A).BBasis s i n) : Inside ((single A).gsys s i b) A i 0 :=
  ⟨_,_,_,b,by rw [RSys.tateTwist_zero]; exact .refl _⟩

lemma unit : Inside 𝟙ᵣ (SFT.base (Sp ℚ)) 0 0 := by
  rw [← gsys_unit s (unitBBasis s)]
  exact self _

lemma gm : Inside 𝟙ᵣ (Gm ℚ) 1 1 := by
  refine ⟨_,inferInstance,inferInstance,Gm.hbBasis (Sp.pt s) ℚ,?_⟩
  change (𝟙ᵣ).Subquotient ((GSys.lefschetz s).tateTwist (GSys.lefschetz s).dual 1)
  rw [RSys.tateTwist_one, RSys.lineTwist_dual_self]
  exact .refl _

variable [HBFinite]

lemma mono (hy : Inside Y A i t) (f : B ⟶ A)
    (hf : Function.Injective (Betti.pullH ℚ (f.an (Sp.pt s)) i)) :
    Inside Y B i t := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  exact ⟨_,_,_,finBBasis ..,hb.trans ((subquotient_gsys_single s f b _ hf).tateTwist τ t)⟩

lemma sum (hy : Inside Y A i t) (hz : Inside Z B i t)
    [Nonempty (A.pt (Sp.pt s))] [Nonempty (B.pt (Sp.pt s))] (hi : i ≠ 0) :
    Inside (Y.sum Z) (A.prod B) i t := by
  obtain ⟨_,_,_,a,ha⟩ := hy
  obtain ⟨_,_,_,b,hb⟩ := hz
  refine ⟨_,inferInstance,inferInstance,finBBasis ..,(ha.sum hb).trans ?_⟩
  rw [RSys.sum_tateTwist]
  exact (subquotient_gsys_sum s hi a b _).tateTwist τ t

variable [KunB]

lemma tens (hy : Inside Y A i t) (hz : Inside Z B j u) :
    Inside (Y.tens Z) (A.prod B) (i+j) (t+u) := by
  obtain ⟨_,_,_,a,ha⟩ := hy
  obtain ⟨_,_,_,b,hb⟩ := hz
  refine ⟨_,inferInstance,inferInstance,finBBasis ..,(ha.tens hb).trans ?_⟩
  rw [RSys.tens_tateTwist]
  exact (subquotient_gsys_prod s rfl a b _).tateTwist τ _

lemma mul (hy : Inside Y A i t) (hz : Inside 𝟙ᵣ B j u) :
    Inside Y (A.prod B) (i+j) (t+u) := by
  have iso := RSys.isomorphic_reindex (Y.tens 𝟙ᵣ) (Equiv.prodPUnit m)
  rw [← RSys.lineTwist_eq_tens, RSys.lineTwist_unit] at iso
  exact (hy.tens hz).subquot iso.symm.subquotient

end Inside

lemma Padding.hit (pad : Padding) : Hit 𝟙ᵣ 2 2 1 := by
  obtain ⟨_,_,_,_,hs,h,-⟩ := pad
  exact ⟨_,hs,h⟩

namespace Hit

lemma subquot (hy : Hit Y d i t) (h : Z.Subquotient Y) : Hit Z d i t := by
  obtain ⟨_,ha,hb⟩ := hy
  exact ⟨_,ha,hb.subquot h⟩

lemma twist (hy : Hit Y d i t) (a : ℤ) : Hit (Y.tateTwist τ a) d i (t+a) := by
  obtain ⟨_,ha,hb⟩ := hy
  exact ⟨_,ha,hb.twist a⟩

lemma unit : Hit 𝟙ᵣ 0 0 0 :=
  ⟨_,good_base,.unit⟩

lemma gm : Hit 𝟙ᵣ 1 1 1 :=
  ⟨_,good_gm,.gm⟩

lemma reach (hy : Hit Y d i t) : Reach Y :=
  ⟨_,_,_,hy⟩

variable [HBFinite]

lemma sum (hy : Hit Y d i t) (hz : Hit Z e i t) (hi : i ≠ 0) :
    Hit (Y.sum Z) (d+e) i t := by
  obtain ⟨_,ha,ha'⟩ := hy
  obtain ⟨_,hb,hb'⟩ := hz
  have := ha.connected
  have := hb.connected
  exact ⟨_,ha.prod hb,ha'.sum hb' hi⟩

variable [KunB]

lemma tens (hy : Hit Y d i t) (hz : Hit Z e j u) :
    Hit (Y.tens Z) (d+e) (i+j) (t+u) := by
  obtain ⟨_,ha,ha'⟩ := hy
  obtain ⟨_,hb,hb'⟩ := hz
  exact ⟨_,ha.prod hb,ha'.tens hb'⟩

lemma mul (hy : Hit Y d i t) (hz : Hit 𝟙ᵣ e j u) :
    Hit Y (d+e) (i+j) (t+u) := by
  obtain ⟨_,ha,ha'⟩ := hy
  obtain ⟨_,hb,hb'⟩ := hz
  exact ⟨_,ha.prod hb,ha'.mul hb'⟩

lemma pad_unit (pad : Padding) (h₁ : t ≤ i) (h₂ : i ≤ t+t) :
    Hit 𝟙ᵣ i i t := by
  induction t, show 0 ≤ t by omega using Int.leInduction generalizing i with
  | base =>
    obtain rfl : i = 0 := by omega
    exact unit
  | succ t _ ih =>
    by_cases h : t+1 = i
    · subst i
      exact (ih le_rfl (by omega)).mul gm
    · rw [show i = (i-2)+2 by omega]
      exact (ih (by omega) (by omega)).mul pad.hit

lemma pad (pd : Padding) (hy : Hit Y d i t) (h₁ : u-t ≤ j-i) (h₂ : j-i ≤ (u-t)+(u-t)) :
    Hit Y (d+(j-i)) j u := by
  simpa using hy.mul (pad_unit pd h₁ h₂)

end Hit

namespace Reach

lemma unit : Reach 𝟙ᵣ := Hit.unit.reach

lemma single_of_good (ha : Good A d) (b : (single A).BBasis s i n) :
    Reach ((single A).gsys s i b) :=
  ⟨_,_,_,_,ha,.self b⟩

lemma single [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt (Sp.pt s))]
    (b : (single A).BBasis s i n) :
    Reach ((single A).gsys s i b) := by
  obtain ⟨_,ha⟩ := exists_good A
  exact single_of_good ha b

lemma subquot (hy : Reach Y) (h : Z.Subquotient Y) : Reach Z := by
  obtain ⟨_,_,_,h'⟩ := hy
  exact (h'.subquot h).reach

lemma twist (hy : Reach Y) (a : ℤ) : Reach (Y.tateTwist τ a) := by
  obtain ⟨_,_,_,h⟩ := hy
  exact (h.twist a).reach

variable [HBFinite] [KunB]

lemma tens (hy : Reach Y) (hz : Reach Z) : Reach (Y.tens Z) := by
  obtain ⟨_,_,_,h⟩ := hy
  obtain ⟨_,_,_,h'⟩ := hz
  exact (h.tens h').reach

lemma eventual (pd : Padding) (hy : Reach Y) :
    ∀ᶠ a : ℤ in Filter.atTop, ∃ d, Hit Y d (4*a+1) (3*a+2) := by
  obtain ⟨d,i,t,h⟩ := hy
  filter_upwards [Filter.eventually_ge_atTop (max (i-t+1) (max (2*t-i) 0))] with a ha
  exact ⟨_,h.pad pd (by omega) (by omega)⟩

lemma sum (pd : Padding) (hy : Reach Y) (hz : Reach Z) : Reach (Y.sum Z) := by
  obtain ⟨a,⟨_,h⟩,⟨_,h'⟩,ha⟩ := ((eventual pd hy).and
    ((eventual pd hz).and (Filter.eventually_gt_atTop 0))).exists
  exact (h.sum h' (by omega)).reach

end Reach

end OAI.NumberTheory.Transcendence.TopAffine
