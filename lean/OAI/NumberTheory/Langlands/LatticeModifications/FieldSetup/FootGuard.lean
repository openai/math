module

public import OAI.NumberTheory.Langlands.ToriEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shares
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Bounded edges

Arithmetic fitting for the stage edges (bounded offsets and constant turns),
identity, and arbitrary absolute folds. Also some generalities on the ratio
of multipliers.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Langlands

open Filter Tori Langlands.MGL _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p q : Nat.Primes}
    {B : Finset Nat.Primes} {l : S.Scope p} {m : S.Scope q}

private lemma omitted {Z} (v : Place F)
    (h : ∀ w : FinPlace F, w.toPlace = v → w.p ∈ B)
    (e : ∀ i, Idele.eval v (Z i) = 1) : S.FreeAt B Z :=
  ⟨v,h,by rw [Tori.eval_diag,show (fun i => _) = 1 from funext e,map_one]⟩

public lemma freeArch {Z} (e : ∀ w : InfinitePlace F, ∀ i, Idele.eval w.toPlace (Z i) = 1) :
    S.FreeAt B Z := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  exact omitted w.toPlace (fun _ => nofun) (e w)

namespace Maple

variable {J : Type} (M : S.Maple J)

private def run : (J → Idele S.E) →ₜ* (S.Leg → Idele S.E) where
  toFun := (M.ink 1).assign 1
  map_one' := by funext i; rw [Ledger.assign]; cases (M.ink 1).packet i <;> rfl
  map_mul' x y := by
    funext i
    simp only [Pi.mul_apply,Ledger.assign]
    cases (M.ink 1).packet i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    unfold Ledger.assign
    cases (M.ink 1).packet i with
    | none => exact continuous_const
    | some j => exact continuous_apply j

private def trek := (translate M.η).comp M.run

private lemma stop {x} (v : Place F)
    (h : ∀ (σ : S.Emb) (w : Place S.E), w.restrict σ.toRingHom = v →
      ∀ j, Idele.eval w (x j) = 1) (i) :
    Idele.eval v (M.trek x i) = 1 := by
  change Idele.eval v (translate M.η (M.run x) i) = _
  rw [translate_apply,Finset.prod_apply,map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [reflex_apply,map_prod]
  refine Finset.prod_eq_one fun σ _ => ?_
  have e : Idele.eval v (Idele.norm σ.toRingHom (M.run x j)) = 1 := by
    rw [Idele.eval_apply,Idele.norm_apply]
    refine Finset.prod_eq_one fun w _ => ?_
    have : M.run x j w = 1 := by
      change ((M.ink 1).assign 1 x j) w = 1
      rw [Ledger.assign]
      cases (M.ink 1).packet j with
      | none => rfl
      | some k => exact h σ w w.property k
    rw [this,map_one]
  rw [map_zpow,e,one_zpow]

private lemma passes (D D') {x y : J → Idele S.E}
    (hp : p ∉ B) (hq : q ∉ B) (o : S.Overlap B x y) :
    S.FreeAt B (l.gems D / m.gems D' * M.trek (x / y)) := by
  obtain ⟨v,hv,e⟩ : ∃ v : Place F, (∀ w : FinPlace F, w.toPlace = v → w.p ∈ B) ∧
      ∀ (σ : S.Emb) (w : Place S.E), w.restrict σ.toRingHom = v →
        ∀ j, Idele.eval w (x j) = Idele.eval w (y j) := by
    rcases o with h|⟨b,hb,h⟩
    · obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
      exact ⟨v.toPlace,fun _ => nofun,fun _ w => by
        cases w with
        | finite => exact nofun
        | infinite w => exact fun _ j => h j w⟩
    obtain ⟨v,rfl⟩ := FinPlace.p_surjective (K:=F) b
    refine ⟨v.toPlace,fun _ e => by rw [Place.finite.inj e]; exact hb,fun σ w => ?_⟩
    cases w with
    | infinite => exact nofun
    | finite w =>
      intro e j
      exact h j w ((w.p_restrict _).symm.trans (congrArg _ (Place.finite.inj e)))
  refine omitted v hv fun i => ?_
  rw [Pi.mul_apply,Pi.div_apply,map_mul,map_div,M.stop,l.gems_eval_off,m.gems_eval_off,
    mul_one,div_self']
  · intro u e; exact hq (u.property ▸ hv _ e.symm)
  · intro u e; exact hp (u.property ▸ hv _ e.symm)
  · intro σ w g j
    rw [Pi.div_apply,map_div,e σ w g,div_self']

variable {I : Type*} {u : Filter I} (s : l.Rigging J I) (t : m.Rigging J I)

@[expose] public def burn (i) := l.gems (s.retune M i) / m.gems (t.retune M i)

public lemma burn_arch (i) (v : InfinitePlace F) (j) :
    Idele.eval v.toPlace (M.burn s t i j) = 1 := by
  rw [burn,Pi.div_apply,map_div,l.gems_eval_off _ _ v.toPlace (fun _ => nofun),
    m.gems_eval_off _ _ v.toPlace (fun _ => nofun),div_one]

private lemma ratio (i) :
    s.multiplier M i = M.burn s t i * M.trek (s.x i / t.x i) * t.multiplier M i := by
  rw [map_div,burn,div_mul_div_comm]
  exact (div_mul_cancel (s.multiplier M i) _).symm

variable [HaveLocale] [Fit]

public lemma dry (e : s.x = t.x) (safe : m.Safe u (M.burn s t)) :
    M.Shares B u s t :=
  M.shares_of_safe m.geometry_OK safe
    (.of_forall fun i => freeArch (M.burn_arch s t i))
    (.of_forall fun i => by simpa [e] using M.ratio s t i)

omit [HaveLocale] [Fit] in
private lemma still (z) (h : ∀ i, M.burn s t i = z) : m.Safe u (M.burn s t) :=
  m.safe_bounded {diag z} isCompact_singleton (.of_forall fun i => congrArg _ (h i))

public lemma same : M.Shares B u s s :=
  M.dry s s rfl (M.still _ _ 1 fun _ => div_self' _)

public lemma absolute (k k') (es : s.k = fun _ => k) (et : t.k = fun _ => k') (e : s.x = t.x) :
    M.Shares B u s t := by
  apply M.dry s t e
  unfold burn Scope.Rigging.retune Scope.Rigging.D
  rw [es,et]
  exact m.safe_bounded {_} isCompact_singleton (.of_forall fun _ => rfl)

public lemma stage (k k') (es : s.k = fun _ => k) (et : t.k = fun _ => k')
    (hp : p ∉ B) (hq : q ∉ B)
    (bd : ∃ C, IsCompact C ∧ ∀ᶠ i in u, s.x i / t.x i ∈ C)
    (o : ∀ᶠ i in u, S.Overlap B (s.x i) (t.x i)) :
    M.Shares B u s t := by
  refine M.shares_of_safe m.geometry_OK (Z:=fun i => M.burn s t i * M.trek (s.x i / t.x i))
    ?_ (o.mono fun _ => M.passes _ _ hp hq) (.of_forall (M.ratio s t))
  obtain ⟨C,c,h⟩ := bd
  unfold burn Scope.Rigging.retune Scope.Rigging.D
  rw [es,et]
  exact m.safe_bounded _ (c.image (continuous_diag.comp (continuous_const.mul M.trek.continuous)))
    (h.mono fun _ hx => ⟨_,hx,rfl⟩)

