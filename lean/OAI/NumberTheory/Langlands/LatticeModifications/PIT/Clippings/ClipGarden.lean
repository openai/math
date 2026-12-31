module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Solvent
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ClipNest
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! # Sample-eligible address patches -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings

open DG _root_.CategoryTheory Supply Filter Aglet

variable {I J : Type} {M : Machine J} {S : I → Type}
  {p : ∀ i, S i → J} {U : UFrame I} {c : Clippings U M p}

def Sched (c : Clippings U M p) (x : Aglet J) (w : I → Qty) :=
  ∀ᶠ i in U.f, HasWidth (c.row i).st.U c.flat.st.F (fun s => x.w (p i s)) (w i)

def Frost (c : Clippings U M p) (ice : Prop) (x : Aglet J) :=
  ∃ w, c.Sched x w ∧ (ice → c.Still (x.root M) w)

namespace Valid

variable (v : c.Valid) {ice : Prop}
include v

theorem sched {a w} (ok : c.Eligible a w) : c.Sched a.ag w := by
  filter_upwards [v.year,ok] with i u e
  rw [← u.face]
  exact e.width

theorem frost_still {x : Aglet J} (ok : c.flat.Ready x) {w}
    (s : c.Still (x.root M) w) : c.Frost ice x :=
  ⟨w,v.sched (v.eligible ok.root s),fun _ => s⟩

theorem frost_add {x y} (hx : c.Frost ice x) (hy : c.Frost ice y)
    (d : Free c.flat.st.U x y) : c.Frost ice (x+y) := by
  obtain ⟨a,e,r⟩ := hx
  obtain ⟨b,f,s⟩ := hy
  refine ⟨a+b,?_,fun h => ?_⟩
  · filter_upwards [e,f,(v.ae _).mp d] with i x y d using x.union y d
  · filter_upwards [r h,s h,(v.ae _).mp d] with i x1 y1 d
    filter_upwards [x1,y1,d] with k x1 y1 d
    exact (year_add _ d).trans (congrArg₂ (· + ·) x1 y1)

def patch (ice : Prop) (slack : c.Slack) (s : c.flat.Soil) :
    c.flat.Patch (c.Frost ice) :=
  { s.patch with
    add := fun _ _ => frost_add v
    const := fun {x} k h => v.frost_still k ((v.ae _).mp (h.mono fun _ e => e.2) :
      c.Still (x.root M) (fun _ => x.width))
    slack := by
      intro w N t
      obtain ⟨n,u,l,m⟩ := slack N t
      refine ⟨n,u,l,fun x k h => ?_⟩
      classical
      let b i := Classical.epsilon fun z => ∀ᶠ k in (c.row i).st.U.f, n (p i k) = z
      apply v.frost_still k (w := fun i => w (b i))
      filter_upwards [m,(v.ae _).mp h] with i e f
      have b1 : ∀ᶠ k in (c.row i).st.U.f, n (p i k) = b i := Classical.epsilon_spec e
      filter_upwards [b1,f] with k z r
      exact r.2.trans (congrArg w z) }

variable {C : Type} [Category.{0} C] [Preadditive C] {X : c.flat.grove.graph.Rep C}

theorem shelters (slack : c.Slack) (s : c.flat.Solvent X) :
    c.flat.Shelters X c.erase := by
  apply s.shelters (v.patch False slack s.toSoil)
  refine s.toBasic.plotter (fun i => ⟨_,v.sched i.eligible,False.elim⟩) ?_
    (fun e => ⟨e,Shoot.Same.refl ..⟩)
  rintro ⟨a,k⟩ ⟨w,h,-⟩
  exact ⟨⟨a,k,w,v.eligible_of_width k h⟩,rfl⟩

theorem sheltersIce (slack : c.Slack) (s : c.flat.Solvent X) :
    c.flat.Shelters X c.eraseIce := by
  apply s.shelters (v.patch True slack s.toSoil)
  refine s.toBasic.plotter
    (fun i => ⟨_,v.sched i.val.eligible,fun _ => i.property⟩) ?_
    (fun e => ⟨e,Shoot.Same.refl ..⟩)
  rintro ⟨a,k⟩ ⟨w,h,j⟩
  exact ⟨⟨⟨a,k,w,v.eligible_of_width k h⟩,j trivial⟩,rfl⟩

end Valid
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings
