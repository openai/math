module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Kit
import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Final

/-!
# Existence of relaxation
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

private theorem of_frame (hs : s.Free)
    [∀ i, (W i).Sound]
    {C : Stage} {H : V → Stage} {M : ∀ v, (H v).Motion}
    [C.Full] [C.Bounded] [∀ v, (H v).Full] [∀ v, (H v).Bounded]
    (P : PortalFrame s W C M)
    (pos : ∀ v, 0 < wt v)
    (has : ∃ A : BundleFam W, s.FitsBundle A) :
    ∃ R : WC wt, R.Sound ∧ Nonempty (WCPortal s W R) := by
  let K := P.kit pos
  have : K.Law := P.kit_law pos hs has
  let pass {F} (l : P.Ticket F) : P.Pass l.A (K.bundle l) l.c l.h :=
    { l.ready with
      bias := Relax.bias (l.A.Cap l.c)
      relax := by rw [funext (K.deg_bundle l)]; exact l.relax hs }
  have pair {F G} (l : P.Ticket F) (m : P.Ticket G) : (pass l).Pair (pass m) :=
    let n := (l.prod m).label
    { fits := n.ready.fits
      join := n.ready.join
      track v X := (n.ready.track v X).trans (K.red_prod_bundle l m _ _).symm
      bias := Relax.bias (n.A.Cap n.c)
      relax := by rw [funext (K.deg_prod_bundle l m)]; exact n.relax hs }
  exact ⟨K.build, K.sound, ⟨{
    frame := P
    coat e := K.coat ⟨_,_,_,e⟩
    pass e := pass ⟨_,_,_,e⟩
    pair e f := pair _ _
  }⟩⟩

theorem WCPortal.create [StagePortalTheory]
    (s : ScoreScale I) (hs : s.Free) (W : I → WC wt)
    [∀ i, (W i).Sound]
    (pos : ∀ v, 0 < wt v)
    (has : ∃ A : BundleFam W, s.FitsBundle A) :
    ∃ R : WC wt, R.Sound ∧ Nonempty (WCPortal s W R) := by
  obtain ⟨C,hbc,_,hfc,⟨cold⟩⟩ := StagePortalTheory.create s (fun i => (W i).C)
  have := hfc hs
  choose H hot M hb _ hf unit swing using
    fun v => StagePortalTheory.motion s (fun i => (W i).motion v) 1 one_pos
  have hfull (v) := hf v hs
  let P : PortalFrame s W C M := ⟨cold,hot,fun v => (swing v).some,unit⟩
  exact of_frame hs P pos has

end OAI.NumberTheory.ShaFiniteness
