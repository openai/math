module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate

/-!
# Activating a stage from good weather
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush

open Supply Travel Emission _root_.CategoryTheory Filter Topology
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script}

structure Fair (β : TempoBand U) (F : Face) (T : I → Terrain l y) : Prop where
  season : Terrain.Season U F T
  inside {t} : β.time t → Terrain.Season.In F T t.regime.lo

abbrev GoodStage (γ : TempoBand (stage V)) (F : Face) (T : J → Terrain l y) :=
  Fair γ F (T ∘ Sigma.fst)

variable {F : Face} {T : J → Terrain l y} {β : TempoBand U}

lemma fair {δ : TempoBand V} (h : Terrain.Fitting V F T) :
    Fair δ F T where
  season := h.season
  inside _ := h.seasonIn _

lemma goodStage {γ : TempoBand (stage V)} (h : Terrain.Fitting V F T) :
    GoodStage γ F T :=
  fair (h.reindex (stageStep V).reindex)

lemma after_staged {b : U.Branch V} {e : U.Epoch}
    (h : Terrain.Season.After F b T e) :
    Terrain.Season.After F (staged b) (T ∘ Sigma.fst) e :=
  Eventually.mono h fun i s => s.reindex ⟨_,(stageStep V).tendsto_after (b.after (e.inn i))⟩

lemma in_roll {b : U.Branch V} {a : Tempo U}
    (h : Terrain.Season.After F b T a.regime.lo) :
    Terrain.Season.In F T (a.roll b).regime.lo :=
  (b.reindex.eventually_iff (P := fun i => Terrain.Season (b.after (a.regime.lo.inn i)) F T)).mpr h

lemma goodStage_fork {b : U.Branch V} (s : Terrain.Season V F T)
    (h : ∀ t, β.time t → Terrain.Season.After F b T t.regime.lo) :
    GoodStage (fork b β) F T := by
  have s' := s.reindex (stageStep V).reindex
  refine ⟨s',fun {t} ok => ?_⟩
  rcases ok.2 with ⟨a,w,r⟩ | r <;> rw [r]
  · exact in_roll (after_staged (h _ w))
  · refine s'.seasonIn_frozen (.of_forall fun x => ?_)
    change ∀ᶠ _ in (tempo.regime.lo.inn x.2).f, T x.1 = T x.1
    exact .of_forall fun _ => rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Rush

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open Filter Rush Supply Emission Costume
open scoped Ac
variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script}

variable {C : Costumer K} {q : Fuel} {β : TempoBand U} {F : Face}

lemma Hearth.sunrise {R : Theme I} {z : Yearly C R} {w : ∀ i, (z i).View} {A : R.Patch}
    {T : I → Terrain l y}
    (h : Hearth q U F T z w A) (ne : F.Nonempty) (s : Fair β F T) :
    (z.years w).Sunrise β (z.buttons w) (fun _ => q.d) A F where
  nonempty := ne
  flux := h.fueled.flux _
  can o := h.can o.toUnder fun _ mem => s.inside (o.all _ mem)
  age o := h.lights o.toUnder (s.inside (o.all _ (o.valid.first_mem o.nonempty)))

namespace Plate

abbrev dials (P : Plate l C S) : P.film.Dials :=
  fun w => P.actor.buttons (P.win.view w)

variable {P : Plate l C S}

lemma Warm.sunrise (h : P.Warm q) {T : I → Terrain l y} {W : I → ℝ}
    (ne : F.Nonempty) (s : Fair β F T) (w : ∀ᶠ i in U.f, 1 ≤ W i) :
    (P.film.years W).Sunrise β (P.buttons W) (fun _ => q.d) (P.film.patch T) F :=
  (h.hearth s.season w).sunrise ne s

lemma Warm.site (h : P.Warm q) {t : Terrain l y} {w : ℝ}
    (ne : F.Nonempty) (v : tempo.Valid) (fit : t.Fits F) (hw : 1 ≤ w) :
    P.film.Site ⊤ P.dials (fun _ => q.d) F t w :=
  ⟨v,h.sunrise ne (fair (fit.const _)) (.of_forall fun _ => hw)⟩

lemma Warm.active (h : P.Warm q) {T : J → Terrain l y} {W : J → ℝ}
    {γ : TempoBand (stage V)} (ci : V.CI)
    (ne : F.Nonempty) (v : tempo.Valid) (time : γ.time (finalTempo V))
    (s : GoodStage γ F T) (w : ∀ᶠ j in V.f, 1 ≤ W j) :
    P.film.Active γ P.dials (fun _ => q.d) F T W where
  ci := ci
  time := time
  sunrise := h.sunrise (W := W ∘ Sigma.fst) ne s
    (((stageStep V).reindex.eventually_iff (P := fun j => 1 ≤ W j)).mpr w)
  rows := by
    have f : ∀ᶠ j in V.f, (T j).Fits F :=
      ((stageStep V).reindex.eventually_iff (P := fun j => (T j).Fits F)).mp s.season.fits
    exact (f.and w).mono fun _ a => ⟨_,h.site ne v a.1 a.2⟩

end Plate
end OAI.NumberTheory.Langlands.LatticeModifications.Lander
