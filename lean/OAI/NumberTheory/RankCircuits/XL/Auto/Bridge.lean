module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Boundary
public import OAI.NumberTheory.RankCircuits.XL.Auto.Extend
public import OAI.NumberTheory.RankCircuits.XL.Auto.GermAPI
public import OAI.NumberTheory.RankCircuits.XL.Auto.FG

/-!
# The loop bridge

Construct the map to sections of an abstract fiber satisfying LoopLaw;
it is onto with Eisenstein kernel. Then localization and taking the
centered part gives an isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace LoopLaw

variable {p : Primes} {t : Primes → ℤ_[p]}
  {V : Type*} [AddCommGroup V] [DistribMulAction QG V]
  [Module ℤ_[p] V]
  {loop : V → (QG → Divs p) → Prop}
  (h : LoopLaw p loop)
include h

lemma eq {v w} {f} (a : loop v f) (b : loop w f) : v = w :=
  (h.unique a b).mpr (Eventually.of_forall (fun _ => rfl))

lemma exists_section (s : Symb (Divs p)) :
    ∃ z : Sect V, ∀ g, loop (z g) (s g).loop := by
  have (g : GA) : ∃ v, loop v (s g).loop := by
    obtain ⟨N,hN,e⟩ := congrFilter_iff.mp (s.germ_stab g)
    exact h.surj hN _ (Paths.loop_par e)
  choose v a using this
  refine ⟨⟨v,?_,?_⟩,a⟩
  · intro γ g
    refine h.eq (a _) ?_
    rw [Sect.equiv]
    exact h.congr (h.shift (a g) γ) (Paths.loop_shift (s.germ_stab g) γ)
  · filter_upwards [s.smooth] with u e
    intro g
    refine h.eq (a _) ?_
    rw [show s (g*u) = s g from e g]
    exact a g

variable [SMulCommClass QG ℤ_[p] V]

def lift (h : LoopLaw p loop) : Symb (Divs p) →ₗ[ℤ_[p]] Sect V where
  toFun s := (h.exists_section s).choose
  map_add' x y := Sect.ext fun g =>
    h.eq ((h.exists_section _).choose_spec g)
      (h.add ((h.exists_section x).choose_spec g) ((h.exists_section y).choose_spec g))
  map_smul' a x := Sect.ext fun g =>
    h.eq ((h.exists_section _).choose_spec g)
      (h.smul ((h.exists_section x).choose_spec g) a)

lemma lift_loop (s : Symb (Divs p)) (g : GA) :
    loop (h.lift s g) (s g).loop :=
  (h.exists_section s).choose_spec g

lemma lift_shift (g : GA) (s : Symb (Divs p)) :
    h.lift (g • s) = g • h.lift s :=
  Sect.ext fun k => h.eq (h.lift_loop _ k) (h.lift_loop s (k*g))

lemma lift_surjective : Function.Surjective h.lift := by
  have (v : V) : ∃ F : Paths (Divs p), loop v F.loop ∧ ∀ᶠ γ in congrFilter, γ • F = F := by
    obtain ⟨N,hN,f,P,e⟩ := h.total v
    obtain ⟨F,fix,a⟩ := P.paths
    exact ⟨F,h.congr e (congrFilter_iff.mpr ⟨N,hN,a⟩), congrFilter_iff.mpr ⟨N,hN,fix⟩⟩
  choose F a b using this
  intro z
  obtain ⟨L,hL,i⟩ := congrFilter_iff.mp
    (z.finite_range_ig.eventually_all.mpr (fun v _ => b v))
  obtain ⟨M,hM,f⟩ := exists_fixed_full z
  let N := L*M
  have hN : N ≠ 0 := mul_ne_zero hL hM
  have : NeZero N := ⟨hN⟩
  obtain ⟨s,fs,e⟩ := exists_sect_comp N (fun j => F (z (ig (compRep N j))))
    (fun j γ m => i γ (GammaQ_anti hN (dvd_mul_right ..) m) _ ⟨_,rfl⟩)
  refine ⟨s,(cover_comp N).ext (fs.map _ h.lift_shift)
    (f.mono (Level.full_anti hN (dvd_mul_left ..))) (fun j => ?_)⟩
  refine h.eq (h.lift_loop _ _) ?_
  rw [e]
  exact a _

lemma lift_injective (d : Diagnostic p t) {x y : Symb (Divs p)}
    (lx : Localized p t x) (ly : Localized p t y) (e : h.lift x = h.lift y) : x = y := by
  rw [← sub_eq_zero, ← (lx.sub ly).proj_eq]
  apply Symb.proj_zero_loop d
  intro k
  have a := (h.unique (h.lift_loop x (ig k)) (h.lift_loop y (ig k))).mp (by rw [e])
  exact a.mono fun _ r => sub_eq_zero.mpr r

lemma bridge (d : Diagnostic p t) :
    SymH.IsBridge p t loop (SymH.bridge p t loop) := by
  apply SymH.isBridge_bridge
  refine ⟨h.lift.comp SymH.val, ?_, ?_, ?_, fun x g => h.lift_loop x.val g⟩
  · simp [h.lift_shift]
  · exact fun x y e => SymH.val_injective
      (h.lift_injective d x.localized_val y.localized_val e)
  intro s
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.centered_val.map _ h.lift_shift, x.localized_val.map _ h.lift_shift⟩
  obtain ⟨x,rfl⟩ := h.lift_surjective s
  rintro ⟨c,l⟩
  have e := map_proj_of_local _ h.lift_shift x l
  have b := proj_local t x
  have a : Centered (proj p t x) := by
    intro g m
    exact h.lift_injective d (b.shift g) b (by rw [h.lift_shift,e,c _ m])
  exact ⟨SymH.of _ a b, by rw [LinearMap.comp_apply,SymH.val_of,e]⟩

end LoopLaw

theorem germs : Germs where
  par_ext _ _ h _ _ hf hg e := par_ext h hf hg e
  par_finite := par_finite
  symbol_par := symbol_par
  bridge d _ _ _ _ _ _ h := h.bridge d

end OAI.NumberTheory.RankCircuits.XL.Auto
