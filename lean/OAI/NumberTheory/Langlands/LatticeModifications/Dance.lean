module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Chime
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.OrbitAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Reflection
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Snare

/-!
# Chime on any valid studio
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG Torsion Filter Probe _root_.CategoryTheory
-- As in Scene
set_option backward.isDefEq.lazyProjDelta false

lemma Torsion.Slit.inside {A : TriCat.{0}} {X : A} {f g : X ⟶ X} (s : Slit A f g)
    {q : Cuts A} {a} (h : q.Ioc a (a+1) X) : s.In q a :=
  ⟨h, Stern.period_range q s.tri.ext s.other_tri.ext h h⟩

private theorem slit_iff {A : TriCat.{0}} {X : A} {f g : X ⟶ X} :
    Nonempty (Slit A f g) ↔ Stern.Split A g f :=
  ⟨fun ⟨s⟩ => ⟨_,_,_,_,_,_,s.tri,s.other_tri,s.reverse,s.factor⟩,
   fun ⟨_,_,_,_,_,_,t,u,e,f⟩ => ⟨⟨_,_,_,_,_,_,t,u,f,e⟩⟩⟩

open Lab

variable {ι : Type} {U : Studio ι} {L : Lab ι}
variable {Y : Mint U.heart} {r : ℝ}
variable {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι} {P : U.test.Pencil d s}

variable [CanvasLaw]

variable [Flight.OrbitAPI] [Finite ι]

private lemma dance (y : Y.Good r) (h : U.High P) (c : s.Full)
    (ent : s.route.Enters (orthant σ) L)
    {g : U.seed.Rep C.Obj} {a}
    (beam : ProbeBeam L s ((U.film P).post Y.up) p g a) :
    U.Waltzes g := by
  obtain ⟨j,m,e⟩ := beam
  have lit := h.lit y e
  refine ⟨?_,?_⟩
  · intro x _ _ w
    refine slit_iff.mpr (Stern.split_reflect j y.metal
      (fun z hz => ⟨_,_,m hz (ent.maps hz)⟩) ?_)
    filter_upwards [lit x,w.high y e h] with t k g
    exact ⟨k,k,slit_iff.mp g⟩
  · intro x x' _ _ _ _ t t'
    let b : Bool → U.seed.Obj := fun i => if i then x else x'
    have m' : j.Shines s.cone s p a := fun _ hz _ => m hz (ent.maps hz)
    obtain ⟨z,_,k⟩ := m'.tiny y.metal c.covers (fun i => g.obj (b i)) (fun i => lit (b i))
      (show (0:ℝ)<1/2 by norm_num)
    have hk (i) : (p z).Ioc (-(1/2)) (-(1/2)+1) (g.obj (b i)) := by
      rw [show (-(1/2:ℝ)+1) = 1/2 by norm_num]
      exact k i
    exact t.functorial_in t' (Slit.inside _ (hk true)) (Slit.inside _ (hk false))

theorem Studio.Valid.chime {n} (v : U.Valid L n) : U.Chime L := by
  obtain ⟨w,wf,wa⟩ := Plank.exists_full L
  have c := wf.stencil
  have ent := c.enters_of_dir (fun i => (wa _ i.property).nn)
  have t i : U.test.cone.Pos (qr (w.stencil.dir i)) := by
    have e := v.inside (show ic (qr (w.stencil.dir i)) ∈ L.tube by
      rw [mem_tube,im_ic]; exact wa _ i.property)
    rwa [mem_tube,im_ic] at e
  obtain ⟨_,_,⟨P⟩⟩ := v.rich.pencil _ t
  have h := v.high P (c.enters_of_dir (fun i => (t i).nn))
  exact {
    stage m := dance U.heart.master.toGood h c ent (v.beam m U.heart.master.toGood P)
    display y := dance y h c ent (v.shadow_beam y P)
    via := by
      intro _ _ y _ _ _ _ _ _ _ f e
      exact dance y h c ent ((v.shadow_beam y P).comp f e)
  }

end OAI.NumberTheory.Langlands.LatticeModifications
