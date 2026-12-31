module

public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cover
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SubpacketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.SmallerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LanternClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure

/-! # Smaller certificate billing -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open AG Space Wall WT Mint Lightbox Subpacket
open scoped AG.Concrete

theorem cover {R : Roster} [Good (pt R.k)] [MarkProper R.p R.k R.n R.E] [ReelBase R]
    [Subsingleton R.I]
    {S : Shape R} {A : Ordnance S}
    (r : Roomy A) (p : A.D.Portrait) {σ : Type} [Finite σ] {d : Dial S σ}
    (hd : d.Valid)
    {a l : ℕ} {i : R.I} (j : ℕ) (high : A.floor ≤ l) (bright : S.Bright l)
    (q : Years S a l) (W : Subbranch (hanging (q.2.1.height i))) :
    ∃ _ : TrayAPI R.p R.k R.n R.E, Ensemble.Cover A d j high q W := by
  have := chowField R.k R.p
  have := eAPI R.k
  obtain ⟨s,t⟩ := (lightbox R).2.1 S i (q.2.1.height i)
  exact ⟨inferInstance, Ensemble.cover A d j high bright q W s t
    ((lightbox_smaller _).masked W) (lightbox_underprint i bright q)
    (lightbox_lantern _ W) (fun b => ensemble r p hd j _ b _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
