/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Edge
public import OAI.NumberTheory.RankCircuits.EC.Budget

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

namespace Pack
variable {R} (P : R.Pack)
open Book Stage Tariff

variable (x : C.Loop) {I : NSA.Obj.{0}}

/-- Perturbed labels and disjoint edge budgets. -/
structure Mesh (z : I → Ink) where
  ink : I → Ink
  edge : I → I → P.Sheet → Tariff C.k
  legal_ink : Legal ink
  legal_edge : Legal edge
  repaint (i) : R.Repaint (z i) (ink i)
  fund (i j s) : S.Fund (edge i j s)
  fee (i j s) : S.fee (edge i j s) =ₐ[S.D.r] R.charge (z i - z j) / P.T
  apart (i j s k t) : j ≠ k ∨ s ≠ t → (edge i j s).Apart (edge i k t)
  hit (i j s t) : P.Exchange x (ink i) (ink j) s t (edge i j (P.turn s t))

attribute [legal] Mesh.legal_ink Mesh.legal_edge

private theorem approx_fee {z w} (r : R.Repaint z w) {D : Tariff C.k} (n : 0 ≤ D)
    (d : S.amount D =ₐ[S.r.v] (tint C.E w / P.m^2) / S.N) :
    S.Fund D ∧ S.fee D =ₐ[S.D.r] R.charge z / P.T := by
  rw [show tint C.E w / P.m^2 / S.N = R.q w / (R.η * P.m^2) by
    unfold q
    field_simp [R.price.1.ne']] at d
  have m : S.Modest D := .nn n (by trop only [d,r.fresh.small,R.below,P.rates])

  refine ⟨⟨n,m⟩, ?_⟩
  have d' : S.amount D =ₐ[S.r.v] R.q z / (R.η * P.m^2) := by
    xtrop only [d,P.rates,r.approx,(R.q w - R.q z)/(R.η*P.m^2)]
  rw [m.fee_eq,r.old.eq,P.T_pack,
    ← Scale.res_div (by trop only [r.old.small,R.below])
      (by trop only [P.rates]) (by trop only [P.rates])]
  rtrop only [d',m.amount]

@[internal] def Web (I : NSA.Obj.{0}) (loss : ℝˢ) : NSA.Obj.{0} :=
  ★[p := P.f](p.Web I loss)

variable {P} {loss : ℝˢ} (w : P.Web I loss)

@[internal] def dye (i : I) : Ink := ★(w.z i)

@[internal] def thread (i j : I) (s : P.Sheet) : Tariff C.k := ★(w.edge i j s)


@[internal] private def floorCost (C : Cabinet) : ℝˢ :=
  ★[j := C.job]((j.k:ℝ)^12 + 2*(j.k:ℝ)^7 + 1)

private theorem floor_good : 0 ≤ floorCost C ∧ S.r.Mod (floorCost C / S.N) := by
  rw [show floorCost C = (Igneous.depthN C.E:ℝˢ)^12 + 2*(Igneous.depthN C.E:ℝˢ)^7 + 1 by
    standardize; norm_num]
  trop only [C.depth]

private theorem woven (i j) (s t)
    (d : S.Fund (thread w i j (P.turn s t)))
    (k : R.Mark (dye w i)) (m : R.Mark (dye w j)) :
    P.Exchange x (dye w i) (dye w j) s t (thread w i j (P.turn s t)) := by
  let T := thread w i j (P.turn s t)
  let z := dye w i - dye w j
  let u := T.deg + tint C.E (dye w j)/2 + tint C.E z + floorCost C
  have nn : 0 ≤ u := by
    have l : 0 ≤ T.deg := deg_nn d.nn
    unfold u; trop only [l,floor_good (S:=S)]
  have small : S.r.Mod (u/S.N) := by
    unfold u
    rw [add_div,add_div,add_div,div_right_comm _ 2]
    change S.r.Mod (S.amount T + _ + _ + _)
    dsimp only [T,z]
    trop -triggers only [d.modest.amount,m.mod,(k.sub m).mod,floor_good (S:=S)]


  obtain ⟨a,alt,h,joint⟩ :
      ∃ a : C.k.K, logHt a ≤ u ∧
      C.Sign (stamp C (dye w i) + arch u - stamp C (dye w j)) (C.const a * C.lamp x z) ∧
      ∀ q, C.Sign (stamp C (dye w i) + arch u - T + post C.E 0)
        (P.eval x (dye w i) s q - C.const a * C.lamp x z * P.eval x (dye w j) t q) := by
    have budget : T.deg + tint C.E (dye w j)/2 + tint C.E z + floorCost C ≤ u := le_rfl
    generalize u = price at budget ⊢
    dsimp only [T,z] at budget ⊢
    standardize with budget
    norm_num at budget
    obtain ⟨a,_,height,b⟩ := w.ticket i j s t price budget
    refine ⟨a,height,?_,?_⟩
    · intro q; refine (b (x q)).1.mono ?_
      unfold EC.Job.Palette.Web.fare EC.Job.postage
      apply le_of_eq; norm_num; abel
    · intro r q; refine ((b (x q)).2 r).mono ?_
      unfold EC.Job.Palette.Web.fare EC.Job.postage
      apply le_of_eq; norm_num; abel

  refine ⟨arch u,a,⟨arch_nn nn,Modest.arch small⟩,?_,?_,h,joint⟩
  · generalize u = price
    standardize
    intro v
    change min _ _ ≤ 0
    apply min_le_iff.mpr
    apply or_iff_not_imp_left.mpr
    intro p
    exact le_of_eq ((w.fair _ _ _ v (lt_of_not_ge p)).arch price)
  · unfold Lite
    trop only [alt,small,logHt_nn a]


private theorem weave (z : I → Ink) (o : I)
    (fix : dye w o = z o)
    (h : ∀ i, R.Repaint (z i) (dye w i))
    (tiny : S.r.Tiny (loss / S.N)) :
    ∃ m : P.Mesh x z, m.ink o = z o := by
  have n (i j s) : 0 ≤ thread w i j s := by standardize; exact w.pos _ _ _
  have d (i j s) : S.amount (thread w i j s) =ₐ[S.r.v]
      tint C.E (dye w i - dye w j) / P.m^2 / S.N := by
    have a : |(thread w i j s).deg - tint C.E (dye w i - dye w j) / P.m^2| ≤ loss := by
      standardize; norm_num; exact w.degree ..
    unfold amount
    have q := div_le_div_of_nonneg_right a S.N_pos.le
    rw [← abs_of_pos S.N_pos,← abs_div,sub_div,abs_of_pos S.N_pos] at q
    trop -triggers only [q,tiny]
  have price := fun i j s => P.approx_fee ((h i).sub (h j)) (n i j s) (d i j s)
  refine ⟨⟨dye w,thread w,by legal,by legal,h,fun _ _ _ => (price ..).1,
    fun _ _ _ => (price ..).2,?_,fun i j s t =>
      woven x w i j s t (price ..).1 (h i).fresh (h j).fresh⟩,fix⟩
  intro i j s k t ne
  standardize with ne
  intro v
  by_contra! p
  obtain ⟨p,q⟩ := lt_min_iff.mp p
  obtain ⟨rfl,rfl⟩ := w.unique _ _ _ _ _ v p q
  simp at ne


variable (P)

private theorem obtainWeb [hfin : HFinite I] (o : I) (z : I ⟶ᵢ fixed EC.Z) (B H : ℝˢ)
    (bk : (Igneous.depthN C.E : ℝˢ) ≤ B) (bm : P.m ≤ B)
    (bi : (hcard I : ℝˢ) ≤ B) (big : 1 ≤ H)
    (p : ∀ i, Paint C.E (z i))
    (budget : ∀ i, tint C.E (z i) ≤ H) :
    ∃ w : P.Web I (B^50 * (1 + H / (Igneous.masterN C.E : ℝˢ)^2)),
      dye w o = z o ∧ ∀ i, tint C.E (dye w i - z i) ≤ B^20 := by
  standardize with hfin bk bm bi big p budget
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at bi
  norm_num at *
  exact EC.Job.Palette.spray _ bk bm bi big z p budget o

open scoped Igneous in
private theorem bounds {c H : ℝˢ} (cm : S.r.Mod c) (hm : S.r.Mod (H/S.N)) :
    let B := max (Igneous.depthN C.E:ℝˢ) (max P.m c)
    S.r.Tiny (B^20 / S.N) ∧
    S.r.Tiny ((B^50 * (1 + H / (Igneous.masterN C.E:ℝˢ)^2)) / S.N) := by
  dsimp only
  rw [mul_add,mul_one,add_div, ← mul_div_assoc,div_right_comm _ ((Igneous.masterN C.E:ℝˢ)^2),
    mul_div_assoc _ H]
  trop only [cm,hm,R.grid,C.depth,P.rates]


theorem mesh [hfin : HFinite I] (o : I) (z : I → Ink) (l : Legal z)
    (hs : S.r.Mod (hcard I)) (m : ∀ i, R.Mark (z i)) :
    ∃ g : P.Mesh x z, g.ink o = z o := by
  have : Testable I := (testable_iff_card _).mpr (by trop [S.r.below])
  obtain ⟨z,rfl⟩ := l.internal
  obtain ⟨j,high⟩ : ∃ j, ∀ i, tint C.E (z i) ≤ tint C.E (z j) := by
    have n : Nonempty I := ⟨o⟩
    standardize with hfin n
    let := Fintype.ofFinite I
    simpa only [Finset.mem_univ,true_and,forall_const] using
      Finset.exists_max_image Finset.univ (fun i => C.E.height (EC.pr (z i))) Finset.univ_nonempty
  have hm : S.r.Mod ((max 1 (tint C.E (z j)))/S.N) := by trop only [(m j).mod]
  let B := max (Igneous.depthN C.E : ℝˢ) (max P.m (hcard I))
  obtain ⟨w,f,v⟩ := P.obtainWeb o z B (max 1 (tint C.E (z j)))
    (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..)) (le_max_left ..)
    (fun i => (m i).paint) (fun i => (high i).trans (le_max_right ..))
  obtain ⟨b,t⟩ := P.bounds hs hm
  refine weave x w z o f (fun i => ⟨m i,?_,?_⟩) t
  · standardize; exact w.mem i
  · change S.r.Tiny (B^20/S.N) at b
    unfold q; trop only [v i,b]
