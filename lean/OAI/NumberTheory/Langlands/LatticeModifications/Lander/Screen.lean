module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
public import OAI.NumberTheory.Langlands.WireSys.ULExist
public import OAI.NumberTheory.Langlands.PortholeRealization
public import OAI.NumberTheory.Langlands.Junction

/-!
# Broadcasting a wire ultraproduct
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open Filter Mirror WireSys
open scoped Ac Topology

variable {L : Ac.{0}} [Tensor L] {I : Type}

structure Screen (U : UFrame I) (S : I → WireSys L) where
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  F : AF L D
  p : Porthole F
  R : WireSys L
  q : UL U S R
  e : R.Emb p.sys

attribute [instance] Screen.abel Screen.measured

namespace Screen

variable {U : UFrame I} {S : I → WireSys L} {T : WireSys L} {j : T.Junction S}

lemma get [RankQuotients.{0}] [HasRealizations.{0}] (v : j.Valid U) :
    Nonempty (Screen U S) := by
  obtain ⟨R,⟨q⟩⟩ := v.bdd.exists_ul
  obtain ⟨D,_,_,F,p,e,_⟩ := R.exists_porthole
  exact ⟨⟨D,F,p,R,q,e⟩⟩

variable (s : Screen U S)

def embed (v : j.Valid U) : T.Emb s.p.sys := s.e.comp (v.emb s.q)

variable {A : I → Gear} {z : ∀ i, TFun L (A i).N}
  (d : ∀ i, ((A i).c.port.pull (z i)).sys.Emb (S i))

def cast : Broadcast U A z s.p where
  cls {X} x := s.e (X := X) (s.q.cls fun i => d i (x i))
  top X := by
    change s.e (X := X) (s.q.cls fun i => d i ⊤) = ⊤
    simp
  sup {X} x y := by
    let a (i) : ((A i).c.port.pull (z i)).sys.pred X := x i
    let b (i) : ((A i).c.port.pull (z i)).sys.pred X := y i
    change s.e (s.q.cls fun i => d i (a i ⊔ b i)) =
      s.e (s.q.cls fun i => d i (a i)) ⊔ s.e (s.q.cls fun i => d i (b i))
    simp
  rank {X} x := by
    change Tendsto (fun i => rk (α := ((A i).c.port.pull (z i)).sys.pred X) (x i)) _
      (𝓝 (rk (s.e _)))
    rw [s.e.rk_app]
    exact (s.q.tendsto_rk _).congr fun i => (d i).rk_app _
  map {X Y} f x := by
    change s.e (s.q.cls fun i => d i (((A i).c.port.pull (z i)).sys.map f _)) =
      s.p.sys.map f (s.e _)
    simp
  cyl {X} Y x := by
    change s.e (s.q.cls fun i => d i (((A i).c.port.pull (z i)).sys.ten.cyl Y _)) =
      s.p.sys.ten.cyl Y (s.e _)
    simp

lemma seen (v : j.Valid U) {X} (a : T.pred X)
    (x : ∀ i, (A i).c.Cut (z i X))
    (h : j.rel a (fun i => d i (x i))) :
    s.embed v a = (s.cast d).cls x :=
  congrArg s.e.app ((v.rel_iff s.q).mp h).symm

end Screen

/-- Principal junction. -/
def spot (S : I → WireSys L) (i : I) : (S i).Junction S where
  rel p x := p = x i

lemma spot_valid (S : I → WireSys L) (i : I) : (spot S i).Valid ⟨pure i⟩ where
  lifts p := by
    classical
    refine ⟨Function.update (fun _ => ⊥) i p, by simp [spot]⟩
  top := rfl
  bot := rfl
  sup h k := congrArg₂ (· ⊔ ·) h k
  inf h k := congrArg₂ (· ⊓ ·) h k
  map f _ _ h := congrArg ((S i).map f) h
  pre f _ _ h := congrArg ((S i).pre f) h
  cyl y _ _ _ h := congrArg ((S i).ten.cyl y) h
  rank h := by
    cases h
    exact tendsto_pure_nhds _ i
  close h t := by
    cases h
    exact dist_eq_zero.mp (tendsto_nhds_unique (tendsto_pure_nhds _ i) t)

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
