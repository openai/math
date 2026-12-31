module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Bank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Outlet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dispensing dividends
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Optimization.Langlands

open _root_.MeasureTheory Down Spindle ED Hull Entangle Reactor
open scoped Ac Matrix.Norms.Elementwise

section

variable {G C : Ac} [Abel G] [Measured G] [Abel C] [Measured C]
  {f : AF G C} {X : G} {Y : C}

private lemma cell_win [LengthComplete C] (x : Lens f X Y) (t : TightAF f)
    (reg : Sb Y → Prop) (r : ∀ U, reg U ↔ ∃ V, x.cut V = U)
    (d : Sb Y → ℝ) {A B} (ab : x.cut A ≤ x.cut B) (u : ℝ) :
    cellProfit reg d ab u = win (d ∘ x.cut) A B u := by
  let a (K : Set.Icc A B) : {V : RankIcc ab // reg V.val} :=
    ⟨⟨x.cut K, x.cut_mono K.2.1, x.cut_mono K.2.2⟩, (r _).mpr ⟨_,rfl⟩⟩
  have s : Function.Surjective a := by
    rintro ⟨⟨U,l,h⟩,m⟩
    change reg U at m
    obtain ⟨V,rfl⟩ := (r _).mp m
    exact ⟨⟨V,(x.cut_le t.faithful).mp l,(x.cut_le t.faithful).mp h⟩,rfl⟩
  unfold cellProfit rawProfit win
  rw [← s.iSup_comp]
  refine iSup_congr fun K ↦ ?_
  change _ - u * (rk (x.cut K) - rk (x.cut A)) = _
  rw [t.cut_rk,t.cut_rk,gain_eq]; rfl

variable {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}
  {F : Cloth S A} [F.Still] {Ω : Type} [MeasurableSpace Ω]
  {Λ : Type} [Fintype Λ]

/-- Sales on slices. -/
abbrev pricing (m : Meter F.Pool Ω) (l : Ω → Λ) (w : W₂ → Width d) (j) :=
  outlet (stall m l j) w ((stall m l j).m 0)

/-- Column assembler. -/
def assemble (x : Lens f (A 0) Y) (m : Meter F.Pool Ω) (l : Ω → Λ)
    (c : Col) (U) :=
  (x.col c).cut (bundle m l c U)

variable [LengthComplete C]

/-- Plane tests can be evaluated on a ticket under a signed twist.
This connects interval payout to the Reactor charts. -/
structure Allowance (x : Lens f (A 0) Y)
    (m : Meter F.Pool Ω) (w : W₂ → Width d) (g : Ω → Mat3) (v : Ω → ℝ)
    (c : Col) (b : Chart (Sb (c.eval Y)) (Fin 2)) : Prop where
  tight : TightAF f
  reg (U) : b.reg U ↔ ∃ V, (x.col c).cut V = U
  paid {z} (h : z ∈ tests (Fin 2)) : ∃ (t : Toll G) (k : J),
    (∀ K, b.d z ((x.col c).cut K) = (twist S t).d k (S.col c (F.m 0)) K) ∧
    (∀ W, RealEntries W → Rated m.measure (fun E ↦ m.cell E (w W))
      ((twist S t).d k (F.m (w W))) (fun s ↦ dividend (g s) (v s) W z))

set_option backward.isDefEq.respectTransparency.types false in
omit [Division] in
private lemma tier_int {μ : Measure Ω} {l : Ω → Λ} (hl : ∀ j, MeasurableSet (bin l j))
    (n : Λ → ℕ) (g : Λ → Ω → ℝ) (i : ∀ j, Integrable (g j) μ) :
    Integrable (fun s ↦ n (l s) * g (l s) s) μ := by
  classical
  have e : (fun s ↦ n (l s) * g (l s) s) =
      fun s ↦ ∑ j, (bin l j).indicator (fun t ↦ n j * g j t) s := by
    funext s; simp [Set.indicator,bin]
  rw [e]
  exact integrable_finsetSum _ (fun j _ ↦ ((i j).const_mul _).indicator (hl j))

lemma Allowance.dispenses [S.Tame]
    {x : Lens f (A 0) Y} {m : Meter F.Pool Ω} {l : Ω → Λ}
    {w : W₂ → Width d} {g : Ω → Mat3} {v : Ω → ℝ}
    {c : Col} {b : Chart (Sb (c.eval Y)) (Fin 2)}
    (a : Allowance x m w g v c b) (hl : ∀ j, MeasurableSet (bin l j)) :
    Dispenses m.measure l g v (fun j ↦ pricing m l w j c) (assemble x m l c) b := by
  intro U V n W hW sale
  change ∀ j, (stall m l j).Sale (w (W j)) (n j)
    (S.col c ((stall m l j).m 0)) (U j) (V j) at sale
  let D j s := dividend (g s) (v s) (W j)
  let K := assemble x m l c U
  let H := assemble x m l c V
  have le : K ≤ H := by
    apply (x.col c).cut_mono
    exact Finset.sup_mono_fun fun j _ ↦ (boxMap m l c j).push_mono (by
      obtain ⟨_,_,_,_,_,_,_,tile⟩ := sale j
      exact tile.le)
  have price {z} (hz : z ∈ tests (Fin 2)) (u : ℝ) :
      Integrable (fun s ↦ n (l s) * D (l s) s z) m.measure ∧
      (rk H - rk K,b.d z H - b.d z K, cellProfit b.reg (b.d z) le u) =
        payout m (n ∘ l) (fun s ↦ D (l s) s z) u := by
    obtain ⟨t,k,degree,r⟩ := a.paid hz
    refine ⟨tier_int hl n (fun j s ↦ D j s z) (fun j ↦ (r _ (hW j)).int),?_⟩
    have e : b.d z ∘ (x.col c).cut = (twist S t).d k (S.col c (F.m 0)) :=
      funext degree
    dsimp only [H,K,assemble]
    erw [cell_win _ a.tight _ a.reg, e, degree, degree, a.tight.cut_rk,a.tight.cut_rk]
    exact bill_payout hl c t k u sale (fun j ↦ r _ (hW j))
  refine ⟨le,(a.reg _).mpr ⟨_,rfl⟩,(a.reg _).mpr ⟨_,rfl⟩,
    congrArg Prod.fst (price (probe_mem 0 0) 0).2, ?_,
    fun z hz u ↦ congrArg (fun b ↦ b.2.2) (price (interior_subset hz) u).2⟩
  have value {z} (hz : z ∈ tests (Fin 2)) :
      b.deg H z - b.deg K z = ∫ s, n (l s) * D (l s) s z ∂m.measure :=
    congrArg (fun b ↦ b.2.1) (price hz 0).2
  intro z
  change b.deg H z - b.deg K z = ∫ s, n (l s) * D (l s) s z ∂m.measure
  obtain ⟨p,hp,q,hq,rfl⟩ := (tests_cone _).exists_sub z
  simp only [map_sub, mul_sub]
  rw [integral_sub (price hp 0).1 (price hq 0).1, ← value hp, ← value hq]
  ring

end

variable {G C : Ac} {f : AF G C} {X : G} {Y : C}

lemma lens_inc (x : Lens f X Y) (c) (i) :
    x.send (x.col c) ((c.pack X).inc i) = (c.pack Y).inc i := by
  induction c with
  | zero => exact Empty.elim i
  | one => exact x.send_aid
  | plus c d h k =>
    cases i with
    | inl i =>
      change x.send ((x.col c).plus (x.col d)) ((c.pack X).inc i ≫ₐ bip.inl) = _
      rw [x.send_seq (x.col c),h,Lens.send_inl]; rfl
    | inr i =>
      change x.send ((x.col c).plus (x.col d)) ((d.pack X).inc i ≫ₐ bip.inr) = _
      rw [x.send_seq (x.col d),k,Lens.send_inr]; rfl

lemma lens_encol {Z : G} (x : Lens f X Y) (g : Mor Z X) (c : Col) :
    encol f (f.map g ≫ₐ x.i.hom) c =
    f.map ((c.pack Z).map (c.pack X) g) ≫ₐ (x.col c).i.hom := by
  apply ((c.pack Z).af f).ext_out
  intro i
  rw [encol,Pack.inc_map,Mor.seq_assoc,← lens_inc x c i,x.commute,
    ← Mor.seq_assoc,← Mor.seq_assoc]
  simp only [Pack.af, ← f.map_seq, Pack.inc_map]

variable [Abel G] [Abel C] [Measured G] {J : Type} {S : Atelier G J}
  [Division] {d : Type} [Fintype d] {A : Diagram d G}
  {F : Cloth S A} [F.Still] {Ω : Type} [MeasurableSpace Ω]
  {Λ : Type} [Fintype Λ]
  (x : Lens f (A 0) Y) (m : Meter F.Pool Ω) (l : Ω → Λ)

abbrev chute (j : Λ) := f.map (route m l j) ≫ₐ x.i.hom

omit [Abel C] in
lemma chute_iso (hl : ∀ j, MeasurableSet (bin l j)) :
    (bipro.desc (chute x m l)).IsIso := by
  unfold chute
  rw [← bipro.desc_seq,← f.biproIso_desc]
  exact ((IsoA.inv_isIso _).seq (f.map_isIso (routes_iso m hl))).seq x.i.hom_isIso

lemma assemble_semble (p : f.Exact) :
    assemble x m l = semble (X := fun j ↦ parcel m l j 0) (fun _ ↦ f) (chute x m l) := by
  classical
  funext c U
  unfold assemble bundle semble
  induction Finset.univ (α := Λ) using Finset.induction_on with
  | empty => simp
  | @insert j s _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Lens.cut_sup _ p,ih]
    congr 1
    rw [Lens.cut,p.sub_push,chute,lens_encol,Mor.seq_push]
    rfl

omit [Fintype Λ] in
lemma routed_lens (p : f.Exact) {j} {U : Sb Y} (e : x.cut (m.cell (bin l j) 0) = U) :
    ∃ z : Lens f (parcel m l j 0) U.obj, z.send x (route m l j) = U.incl := by
  let g := chute x m l j
  have mg : g.Monic := (p.map_monic ((cutFamily m l j).inc_monic 0)).seq x.i.hom_monic
  have h : g.range = U := (Mor.range_seq ..).trans e
  clear e
  subst U
  have k : g.factor.IsIso := Mor.isIso_iff.mpr
    ⟨Mor.Monic.of_seq (g := g.range.incl) (by rw [Mor.factor_incl]; exact mg), g.factor_epic⟩
  let z : Lens f (parcel m l j 0) g.range.obj := ⟨k.iso⟩
  refine ⟨z,z.i.hom_epic.cancel.mp ?_⟩
  rw [z.commute]
  exact g.factor_incl.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
