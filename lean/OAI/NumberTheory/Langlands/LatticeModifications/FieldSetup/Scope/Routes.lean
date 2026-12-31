module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Runway
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunting
import OAI.NumberTheory.Langlands.LatticeModifications.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Extract

/-!
# Braid routes to nearby slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Gale Quake Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {z : S.Timbre p} {r : ℝ} {c : ℕ}

lemma Mast.rotor {a : l.Mast} {u : Bool}
    {e : (a.cue z).String a.side ≃ q.String u} {r'} (tol : q.Toll r') (le : r' ≤ r)
    (bra : Braid r c e) :
    ∃ o : a.Rotor z q (c+1), (∀ s, Braid r (c+1) (o.ride s)) ∧
      (∀ s, o.ride s = e.trans (tol.complete.through u s)) := by
  have hc := tol.complete
  let w := fun s => e.trans (hc.through u s)
  have h (s) : Braid r (c+1) (w s) := bra.trans ((hc.braided tol u s).braid.mono le)
  refine ⟨⟨w,?_,?_, fun _ s j => (h s).shift j _, ?_, ?_⟩, h, fun _ => rfl⟩
  · intro x
    obtain ⟨y,hx,_⟩ := hc.pairing u true (e x)
    have he (s) : w s x = y.string s :=
      (congrArg _ hx.symm).trans (hc.through_eq u s y)
    rw [he, he]
    exact y.compat
  · intro b
    exact ⟨e.symm (b.string u), fun s => by simp only [w,Equiv.trans_apply,
      Equiv.apply_symm_apply,hc.through_eq]⟩
  · intro x s n hx
    rw [Nat.cast_add]
    exact (h s).bounded hx
  · intro x s n hx
    rw [Nat.cast_add]
    simpa only [Equiv.symm_apply_apply] using (h s).symm.bounded hx

-- Aligned rotation interface
namespace Rig.Rotor

variable {a : l.Rig}

attribute [local instance] diagLaw

lemma routes [ShuntingAPI]
    (op : q.Open) (h : Reaches q false (a.cue z) a.side) :
    ∃ D, ∃ fit : l.Fits q.shape (q.shape.etc a.active) D, ∃ r c B,
      ∀ T, ∃ δ, ∀ z', TagSynch δ q.tag z' →
        ∃ z'', ∃ o : a.mast.Rotor z'' (q.retune z') c, TagSynch T z'' z ∧ o.Pumps B r ∧
          (∀ s, Braid r c (o.ride s)) ∧
          (∀ s aux d, o.ride s (a.cm aux z'') = ((q.retune z').pose fit aux d).string s) := by
  have hf : l.Fits a.shape (a.shape.etc a.active) 0 := a.fits
  obtain ⟨k,hk,r,c,d,w⟩ := h.flight
  have hk : z = turned k q.tag := hk
  obtain ⟨_,_,sh⟩ := w _ (.refl _)
  obtain ⟨r',d',_,_,tol⟩ := op.local_toll
  obtain ⟨B,_,pump⟩ := ShuntingAPI.braid l (c+1)
  refine ⟨_,sh.symm.fits hf,max r r',c+1,B,fun T => ?_⟩
  obtain ⟨δ,turn⟩ := turned_continuous p k T
  refine ⟨max (max d d') δ, fun z' hz => ?_⟩
  have hnear : TagSynch T (turned k z') z := by
    rw [hk]
    exact turn (hz.symm.mono (le_max_right ..))
  have near := hz.mono (le_max_left ..)
  obtain ⟨e,bra,sh⟩ := w z' (near.mono (le_max_left ..))
  have tol := tol (q.retune z') rfl (near.mono (le_max_right ..))
  obtain ⟨o,b,eq⟩ := Mast.rotor (a := a.mast) (z := turned k z') tol (le_max_right r r')
    (bra.symm.mono (le_max_left ..))
  have s (i) : Shuttle (-k) (o.ride i) := by
    rw [eq]
    simpa only [add_zero] using sh.symm.trans (tol.complete.shuttle false i)
  exact ⟨_,o,hnear,fun i => pump le_rfl (b i) _,b,
    fun i aux d => (s i).carry rfl hf _ aux d⟩

end Rig.Rotor

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
