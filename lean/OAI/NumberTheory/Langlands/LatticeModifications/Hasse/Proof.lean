module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.FlagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Powers
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.Lang
public import OAI.NumberTheory.Langlands.AG.ProperDescent

import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Tower.IncTower
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.ModelFlags
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Descend
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Graph.Tune
import OAI.NumberTheory.Langlands.AG.PerfectionClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Proofs of flag and power APIs -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG _root_.OAI.NumberTheory.Langlands.Witt Action Pair
variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}

lemma mul_aux {T : MatUnit n (Ghost p A)}
    (hs : (std D T).HasSig s) {f} (hf : Pair.Adapted D s T f) (z) :
    Pair.Adapted D s T (f*z) ↔ s.Roof p D z := by
  obtain h | h := subsingleton_or_nontrivial A
  · constructor
    · exact fun _ => ⟨fun _ _ _ _ _ => Subsingleton.elim ..,fun _ _ _ _ _ => Subsingleton.elim ..⟩
    · intro _ K _ _ _ φ; exact (not_nontrivial A (φ.domain_nontrivial)).elim
  have stable := (stable_and_order hs).1
  obtain ⟨g,hg⟩ := hs
  rw [← Ringing.mul (hf.pass g hg) hg rfl stable]
  exact ⟨fun hz => hz.pass g hg, fun hz => hz.adapted hg⟩

private lemma get_clear [LangMatrixAPI] {g : x.Graph s} (hg : g.Full) (hx : x.M = Lat.std p n A)
    (h : s.Stable) (hd : 0 < D) :
    ∃ (B : Type) (_ : CommRing B) (_ : ZeroCast B p) (_ : PerfectRing B p)
      (φ : A →+* B), φ.Etale ∧ Function.Surjective (PrimeSpectrum.comap φ) ∧

        ∃ (g' : (x.map φ).Graph s), g'.Full ∧ ∃ f, Ringing g' f := by
  obtain ⟨B,_,_,_,φ,e,u,f,q⟩ := g.tune hx
  obtain ⟨C,_,_,_,ψ,e',u',z,k⟩ := q.sound (hg.mapped φ) (std_change hx φ) h hd
  refine ⟨C,inferInstance,inferInstance,inferInstance,ψ.comp φ,
    RingHom.Etale.stableUnderComposition _ _ e e',
    by rw [PrimeSpectrum.comap_comp]; exact u.comp u', ?_⟩
  rw [Pair.map_comp]
  exact ⟨_,(hg.mapped φ).mapped ψ, z,k⟩

public theorem flagProof [Grass.API] [LangMatrixAPI] : FlagAPI where
  flag p _ n b D A _ _ _ := {
    unique := fun h hs =>
      (Constant.exact_of_field Tower.modelAPI h (fun φ => hs.mapped φ)).2
    stable := fun _ hs => (stable_and_order hs).1
    map := by intro _ _ _ hs _ _ _ _ φ; exact hs.mapped φ
    field := fun h hs => (Constant.exact_of_field Tower.modelAPI h hs).1
    arrow := fun _ a => a.move_hasSig
    order := fun _ hs => (stable_and_order hs).2 _
    closed := fun h => Constant.closed Tower.modelAPI h
    adapted_mul := fun _ hs _ hf => mul_aux hs hf
    adapted_arrow := fun _ g a _ => Pair.adapted_arrow g a
    adapted_pass := fun _ hs _ => Pair.adapted_pass hs
    adapted_exists := by
      intro s T _ hs hd
      obtain ha | ha := subsingleton_or_nontrivial A

      · refine ⟨A,inferInstance,inferInstance,inferInstance,RingHom.id _,
          RingHom.Etale.of_bijective Function.bijective_id,
          by rw [PrimeSpectrum.comap_id]; exact Function.surjective_id,1,?_⟩
        intro K _ _ _ ψ; exact (not_nontrivial A ψ.domain_nontrivial).elim
      obtain ⟨B,_,_,_,φ,e,u,z⟩ := get_clear hs.choose_spec rfl (stable_and_order hs).1 hd
      rw [std_map] at z
      obtain ⟨g,hg,f,q⟩ := z
      exact ⟨B,inferInstance,inferInstance,inferInstance,φ,e,u,f,q.adapted hg⟩
  }
  exists_sig := fun h => ⟨_,h.actualHasSig⟩




public theorem powersProof [Grass.API] [FlagAPI]
    (up : ∀ (k : Type) [CommRing k], ProperDescent k) :
    PowersAPI where
  powers := by
    intro p _ n b D k _ _ _ _ X G _ _ s F L h q σ hσ P c hc hr
    have := up k
    exact Model.powers h q hσ
      (fun _ hu => (PerfectLocal.red_closedImm p hu).universallyClosed)
      P c hc hr (Tower.modelAPI h σ).some

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
