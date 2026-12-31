module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Anchor

@[expose] public section
noncomputable section

/-!
# Spectral specialization

A criterion to see analytic frames track a marked special curve:
check on classical reductions only, allowing arbitrary changes of
frames there.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open AlgebraicGeometry.Langlands
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

variable {I : Type} (u : Ultrafilter I)

open Filter

variable (F) in
/-- Supplies for a charted space from ultrapower exactness. -/
structure Signals (X : Space R.k) : Prop where
  realize {J : Type} (u : Ultrafilter J) (p : J → X F.ring) :
    ∃ y : X (Surf J F.ring), ∀ᶠ i in (u : Filter J), X.map (proj _ i) y = p i
  equal {J : Type} (u : Ultrafilter J) {x y : X (Surf J R.home)} :
    (∀ i, X.map (proj _ i) x = X.map (proj _ i) y) →
      X.map (spec u) x = X.map (spec u) y

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

/-- On classical points, the predicted reductions are the actual ones. -/
def Plays (ct : Y.Activation r C) (d : D.Stone)
    (p : (A →ₐ[F.K] F.K) → RootPt Y.special R.home) (v : C.Tune (F.perf A)) : Prop :=
  ∀ z, ∃ q, Reach (p z) (ct.root d (v.map (F.eval z)).toFramed q)

variable {ct : Y.Activation r C} {d : D.Stone} {p : (A →ₐ[F.K] F.K) → RootPt Y.special R.home}
  {v : C.Tune (F.perf A)}

private lemma sample (h : Signals F Y.space) (hp : Plays ct d p v)
    (μ : Ultrafilter (A →ₐ[F.K] F.K)) {P : (A →ₐ[F.K] F.K) → Prop} (hP : ∀ᶠ z in μ.toFilter, P z) :
    ∃ t : (A →ₐ[F.K] F.K) → (A →ₐ[F.K] F.K), (∀ᶠ z in μ.toFilter, t z = z) ∧ (∀ z, P (t z)) ∧
      ∃ y : Y.space (Surf _ F.ring),
        ∀ z, ∃ a ha b, Ink ct v (F.eval (t z)).ball (𝟙 _) F.red ((p (t z)).act a ha) b
                        (Y.space.map (proj _ z) y) := by
  choose q eq using hp
  let w z := (v.map (F.eval z)).toFramed
  obtain ⟨y,hy⟩ := h.realize μ (fun z => ct.pt d (w z) (q z))
  classical
  let Good z := P z ∧ Y.space.map (proj _ z) y = ct.pt d (w z) (q z)
  have ae : ∀ᶠ z in μ.toFilter, Good z := hP.and hy
  obtain ⟨z₀,h₀⟩ := ae.exists
  let t z := if Good z then z else z₀
  have ok z : Good (t z) := by unfold t; split <;> assumption
  refine ⟨t,ae.mono fun z hz => ite_eq_left hz,fun z => (ok z).1,
    Y.space.map (shore (fun z => proj _ (t z))) y,fun z => ?_⟩
  rw [← Y.space.map_comp,show shore _ ≫ proj _ z = proj _ (t z) by rfl,(ok z).2]
  obtain ⟨a,ha,g⟩ := eq (t z)
  refine ⟨a,ha,?_⟩
  rw [g]
  exact exhibit _ _ _ _ _

private theorem weld (h : Signals F Y.space)
    (z : I → (A →ₐ[F.K] F.K)) (y : Y.space (Surf I F.ring))
    (c : RootPt Y.special (Surf I R.home))
    (hc : ∀ i, ∃ a ha b,
      Ink ct v (F.eval (z i)).ball (𝟙 _) F.red ((c.map (proj _ i)).act a ha) b
        (Y.space.map (proj _ i) y)) :
    Drawn ct v ((soft u).hom.toRingHom.comp (rain z)) (shore (fun _ => 𝟙 _) ≫ soft u)
      (brine u) (c.map (spec u)) := by
  have fans (V : R.Alg) : Fans fun (i : I) (a : Surf I V) => proj _ i a :=
    ⟨fun k => funext k,fun g => ⟨g,fun _ => rfl⟩⟩
  have hr i : foam F.red ≫ proj _ (i : I) = proj _ i ≫ F.red := rfl
  let : PerfectRing (Surf I F.ring) R.p := surf_perf
  let : PerfectRing (Surf I R.home) R.p := surf_perf
  exact blend (y := y) (proj _) (proj _) hr (fans _) (fans _) hc
    (soft u) (spec u) (soft_brine u).symm (fun _ _ => h.equal u)

private lemma tail {x : Berk (F.perf A).B} {μ : Ultrafilter (A →ₐ[F.K] F.K)}
    (hm : Mimics (K := F.K) (A := A) x μ) {t : (A →ₐ[F.K] F.K) → (A →ₐ[F.K] F.K)}
    (ht : ∀ᶠ z in μ.toFilter, t z = z) (a b) (ha : 0 < x b) (hb : x a ≤ x b) :
    ∀ᶠ z in μ.toFilter, ‖Ban.eval (t z) a‖ ≤ ‖Ban.eval (t z) b‖ := by
  filter_upwards [hm a b ha hb,ht] with z hz he
  rwa [he]

theorem stationary (h : Signals F Y.space) {p₀ : RootPt Y.special R.home}
    (hp : Plays ct d (fun _ => p₀) v) : Stationary ct p₀ v := by
  intro x
  obtain ⟨μ,hm⟩ := mimic (K := F.K) (A := A) x
  obtain ⟨z,hz,_,y,hy⟩ := sample h hp μ (P := fun _ => True) (.of_forall fun _ => trivial)
  let s := sounding μ z x (tail hm hz)
  refine ⟨s,s.pour,?_⟩
  have e : (CommAlgCat.ofHom (Algebra.ofId R.k (Sand R μ)) : R.home ⟶ Sand R μ) =
      (shore (fun _ => 𝟙 _) ≫ spec μ : R.home ⟶ Sand R μ) := by
    ext
  change Drawn (E := Sand R μ) ct v s.φ s.k s.ρ (p₀.map (CommAlgCat.ofHom (Algebra.ofId R.k (Sand R μ))))
  rw [e,RootPt.map_comp]
  refine weld μ h z y _ (fun i => ?_)
  rw [← RootPt.map_comp,show shore _ ≫ proj _ i = 𝟙 _ by rfl]
  have m : p₀.map (𝟙 _) = p₀ := RootPt.ext (Badge.map_id _) (Y.special.space.map_id _)
  rw [m]
  exact hy _

variable {L : CFF.FunctionField R.k} {T U : Finset L.Places}

private lemma payload (h : Signals F Y.space) (hp : Plays ct d p v)
    {μ : Ultrafilter (A →ₐ[F.K] F.K)} {x : Berk (F.perf A).B}
    (hm : Mimics (K := F.K) (A := A) x μ)
    {Γ : CFF.Frame F.K U A} {Z : R.Alg} {incl : Z ⟶ L.Gen} {b : RootPt Y.special Z}
    (hz : ∀ᶠ z in μ.toFilter, ∃ a, Lands Γ (F.eval z).ball incl a ∧ b.map (a ≫ F.red) = p z) :
    ∃ s : Sea (F.perf A) x, ∃ a, Lands Γ s.φ incl a ∧
      Drawn ct v s.φ s.k s.ρ (b.map (a ≫ s.ρ)) := by
  obtain ⟨z,tz,ok,y,hy⟩ := sample h hp μ hz
  choose a ha hp' using ok
  let s := sounding μ z x (tail hm tz)
  refine ⟨s,shore a ≫ soft μ,?_,?_⟩
  · intro c d f e r X Y h₁ h₂
    change (soft μ).hom (rain z X) * (soft μ).hom (shore a f) = (soft μ).hom (rain z Y)
    rw [← map_mul]
    exact congrArg _ (funext fun i => ha i _ _ _ e _ _ _ h₁ h₂)
  · change Drawn (V := Basin F μ) (E := Sand R μ) ct v s.φ s.k (brine μ)
      (b.map ((shore a ≫ soft μ) ≫ brine μ))
    rw [Category.assoc,soft_brine,← Category.assoc,RootPt.map_comp]
    refine weld μ h z y _ (fun i => ?_)
    rw [← RootPt.map_comp]
    rw [show (shore a ≫ foam F.red) ≫ proj _ i = a i ≫ F.red by rfl,hp']
    exact hy _

theorem beacon (h : Signals F Y.space)
    (tu : T ⊆ U) (Γ : CFF.Frame F.K U A) (b : BG Y.special L T)
    (hp : Plays ct d (fun z => b.center (Γ.branch z).w) v) : Beacon ct b Γ v := by
  intro x
  obtain ⟨μ,hm⟩ := mimic (K := F.K) (A := A) x
  by_cases k : ∃ᶠ z in μ.toFilter, ∃ w : T, (Γ.branch z).w = w
  · obtain ⟨w,hw⟩ := frequently_exists.mp k
    obtain ⟨s,a,ha,hb⟩ := payload h hp hm ((Ultrafilter.frequently_iff_eventually.mp hw).mono
      fun z hz => lands_zero Γ z b hz)
    obtain ⟨e⟩ := s.pour
    exact ⟨s,e,.inr ⟨_,w.property,a,ha.island (tu w.property) e,hb⟩⟩
  · obtain ⟨s,a,ha,hb⟩ := payload h hp hm ((not_frequently.mp k).mono
      fun z hz => lands_open Γ z b (fun hw => hz ⟨⟨_,hw⟩,rfl⟩))
    obtain ⟨e⟩ := s.pour
    exact ⟨s,e,.inl ⟨a,ha.mainland tu e,hb⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
