module

public import OAI.NumberTheory.ShaAV.Poincare.Sub
public import OAI.NumberTheory.ShaAV.Line.Bilinear
import OAI.NumberTheory.ShaAV.Poincare.Torsion
import OAI.NumberTheory.ShaAV.Poincare.PicBound

/-!
# Poincaré complement

To an abelian subvariety H of X associate the homomorphism `pairPic : X → Pic H` via
the hyperplane bundle. Its kernel K is closed, meeting H in a finite subgroup
(seesaw). The image has 2-torsion subgroup of size at most |H[2]| by `PicBound`.
Counting torsion in the image of H then shows H + K contains the 2-power torsion
of X; hence H + K = X.
-/

@[expose] public section
noncomputable section

namespace SAV

theorem finite_of_relIndex {A : Type*} [AddGroup A] {B C : AddSubgroup A}
    (hle : B ≤ C) (hi : B.relIndex C ≠ 0) (hb : Finite B) : Finite C := by
  apply Nat.finite_of_card_ne_zero
  rw [← AddSubgroup.relIndex_bot_left,
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le hle, AddSubgroup.relIndex_bot_left]
  exact mul_ne_zero Nat.card_pos.ne' hi

namespace PV

/-- A morphism from an irreducible variety pulling the hyperplane line back
to a trivial line is constant. -/
theorem const_of_cls_pull_hyper {X Y : PV} (hx : X.Irred) {f : X → Y} (r : X.Reg Y f)
    (h : X.cls (X.pull Y f Y.hyper) = 1) (x y : X) : f x = f y := by
  obtain ⟨t, ht⟩ := cls_eq_one_iff.mp h
  have he (i) : Y.coord (f x) i = Y.coord (f y) i / t y * t x :=
    (div_eq_iff (ht.ne x)).mp (Line.ratio_const (Line.comp_mem (Y.var_mem_Γ i) r) ht hx x y)
  apply Y.ext
  intro i j
  rw [he i, he j]
  ring

end PV

namespace AV.GoodSubgroup

open PV

variable [CubeLaw] {X : AV} {H : AddSubgroup X} (h : X.GoodSubgroup H)

/-- Pair ambient points with subvariety via hyperplane line class. -/
def pairPic : X →+ Additive h.av.Pic where
  toFun x := .ofMul (h.av.cls (X.poinc X.hyper h.av H.subtype (fun _ ↦ x)))
  map_zero' := by
    change h.av.cls (X.poinc X.hyper h.av H.subtype 0) = 1
    rw [poinc_zero, map_one]
  map_add' x y :=
    X.cls_poinc_add X.hyper h.reg (.const _ _ x) (.const _ _ y)

theorem pairPic_closed : X.IsClosed h.pairPic.ker := by
  let P := X.poinc X.hyper (h.av.prod X) (H.subtype ∘ Prod.fst) Prod.snd
  have res (x : X) : h.av.pull (h.av.prod X) (fun y ↦ (y, x)) P =
      X.poinc X.hyper h.av H.subtype (fun _ ↦ x) :=
    X.pull_poinc _ (h.reg.comp (h.av.reg_fst X)) (h.av.reg_snd X)
      ((Reg.id _).pair (.const _ _ x))
  have hc := isClosed_triv P h.av.irred
  simp_rw [res] at hc
  exact hc

/-- Pairing any morphism to H with a morphism whose image lies in the kernel
gives trivial class. -/
theorem pairPic_trivial {S : PV} {x : S → h.av} {y : S → X}
    (rx : S.Reg h.av x) (ry : S.Reg X y) (hy : ∀ s, y s ∈ h.pairPic.ker) :
    S.cls (X.poinc X.hyper S (H.subtype ∘ x) y) = 1 := by
  have rf := h.reg.comp (h.av.reg_fst S)
  have rg := ry.comp (h.av.reg_snd S)
  have trivial : (h.av.prod S).cls
      (X.poinc X.hyper (h.av.prod S) (H.subtype ∘ Prod.fst) (y ∘ Prod.snd)) = 1 := by
    apply seesaw _ h.av.irred 0
    · intro s
      erw [X.pull_poinc _ rf rg ((Reg.id _).pair (.const _ _ s))]
      exact hy s
    · erw [X.pull_poinc _ rf rg ((Reg.const _ _ 0).pair (Reg.id _))]
      change S.cls (X.poinc X.hyper S 0 y) = 1
      rw [poinc_zero_left, map_one]
  have r := rx.pair (Reg.id _)
  have pull := cls_pull_one trivial r
  rw [X.pull_poinc _ rf rg r] at pull
  exact pull

/-- Any irreducible family of points of H lying in the kernel is constant.
Use that pairing x with −x gives the inverse hyperplane class for the map (x,−x). -/
theorem pairPic_const {S : PV} (hs : S.Irred) {x : S → X} (r : S.Reg X x)
    (hx : ∀ s, x s ∈ H ⊓ h.pairPic.ker) (a b : S) : x a = x b := by
  have hp : S.cls (X.poinc X.hyper S x (-x)) = 1 :=
    h.pairPic_trivial (r.subtype_mk h.closed (fun s ↦ (hx s).1)) r.neg
      (fun s ↦ h.pairPic.ker.neg_mem (hx s).2)
  have hz : S.pull X 0 X.hyper = 1 := S.pull_const X 0 X.hyper
  rw [poinc, add_neg_cancel, hz, one_div, map_inv, inv_eq_one, ← pull_prod_hyper r r.neg] at hp
  exact congrArg Prod.fst (const_of_cls_pull_hyper hs (r.pair r.neg) hp a b)

theorem pairPic_finite : Finite ↥(H ⊓ h.pairPic.ker) := by
  letI := X.top
  have hc : X.IsClosed (H ⊓ h.pairPic.ker : AddSubgroup X) :=
    h.closed.inter h.pairPic_closed
  obtain ⟨B, hle, hb, hi⟩ := exists_goodSubgroup hc
  have : Subsingleton B :=
    ⟨fun a b ↦ Subtype.ext
      (h.pairPic_const hb.av.irred hb.reg (fun s ↦ hle s.property) a b)⟩
  exact finite_of_relIndex hle hi (by infer_instance)

local notation "Two(" G ")" => AddMonoidHom.ker (nsmulAddMonoidHom (α := G) 2)

private theorem cls_pull_two (x : X) :
    h.av.cls (h.av.pull h.av (fun y ↦ 2 • y)
      (X.poinc X.hyper h.av H.subtype (fun _ ↦ x))) =
      h.av.cls (X.poinc X.hyper h.av H.subtype (fun _ ↦ x)) ^ 2 := by
  have r := Reg.const h.av X x
  rw [poinc_comm, X.pull_poinc _ r h.reg (h.av.reg_nsmul 2)]
  exact X.cls_poinc_nsmul _ r h.reg 2

variable [TorusKit]

theorem pairPic_card :
    Finite Two(h.pairPic.range) ∧
    Nat.card Two(h.pairPic.range) ≤ Nat.card (h.av.torsion 2) := by
  let I := ↥Two(h.pairPic.range)
  choose x hx using fun i : I ↦ i.val.property
  let L (i : I) := X.poinc X.hyper h.av H.subtype (fun _ ↦ x i)
  have hL (i : I) : Additive.ofMul (h.av.cls (L i)) = i.val.val := hx i
  have hsq (i : I) : h.av.cls (L i) ^ 2 = 1 := by
    change (2 : ℕ) • Additive.ofMul (h.av.cls (L i)) = 0
    rw [hL]
    exact congrArg Subtype.val (show (2 : ℕ) • i.val = 0 from i.property)
  refine pic_bound (Y := h.av) (X := h.av) (nsmulAddMonoidHom 2)
    (h.av.reg_nsmul 2) (h.av.nsmul_surjective 2 (by decide)) (h.av.torsion_finite 2)
    L ?_ hsq (fun i ↦ (h.cls_pull_two (x i)).trans (hsq i))
  intro i j e
  refine Subtype.ext (Subtype.ext ?_)
  rw [← hL, ← hL]
  exact congrArg Additive.ofMul e

theorem pairPic_sup : H ⊔ h.pairPic.ker = ⊤ :=
  eq_top_of_torsion_le (isClosed_sup h.closed h.pairPic_closed)
    (pow_torsion_le_sup_ker h.pairPic h.pairPic_finite
      (h.av.nsmul_surjective 2 (by decide)) h.pairPic_card.1 h.pairPic_card.2)

include h in
/-- Existence of an isogeny complement to an abelian subvariety. -/
theorem complement : ∃ K : AddSubgroup X, X.GoodSubgroup K ∧ H ⊔ K = ⊤ ∧ Finite ↥(H ⊓ K) := by
  obtain ⟨K, hle, hk, hi⟩ := exists_goodSubgroup h.pairPic_closed
  refine ⟨K, hk, sup_eq_top_of_divisible X.nsmul_surjective h.pairPic_sup hi, ?_⟩
  have := h.pairPic_finite
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective (inf_le_inf_left H hle))

end AV.GoodSubgroup

end SAV
