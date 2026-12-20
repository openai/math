module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Wings

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

open Spectrum

structure Overlap (b l r : Band) : Prop where
  left : l.a = b.a
  right : r.b = b.b
  overlap : r.a < l.b

variable {b l r : Band} {ι : K →+* F} {m : ℕ}

theorem Overlap.tag (h : Overlap b l r) {x : Desk P α} {X : α → 𝓞 K}
    (left : PowerTag ι l m x X) (right : PowerTag ι r m x X) :
    PowerTag ι b m x X := by
  obtain ⟨z,p,q⟩ := exists_between h.overlap
  intro v G c hc
  rcases le_or_gt z c.a with low|low
  · exact right v G c ⟨p.trans_le low, by rw [h.right]; exact hc.2⟩
  rcases le_or_gt c.b z with high|high
  · exact left v G c ⟨by rw [h.left]; exact hc.1, high.trans_lt q⟩
  let i : Band := ⟨c.a,z,c.pos,low⟩
  let j : Band := ⟨z,c.b,c.pos.trans low,high⟩
  have e : G.slab c ∩ half G.H z = G.slab i := by
    ext k
    rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,G.inner_H]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans high⟩,h.2⟩⟩
  have f : G.slab c ∩ half (-G.H) (-z) = G.slab j := by
    ext k
    rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,inner_neg_left,G.inner_H,
      neg_lt_neg_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨low.trans h.1,h.2⟩,h.1⟩⟩
  have cut : IsCut (G.slab c) G.H z := ⟨G.slab_cell _,G.H_ne_zero,fun _ => j.pos.ne'⟩
  let component (b : Band) := (x.world v).M.oe G (G.slab b) ((x.world v).signal X)
  have eq : component i + component j = component c := by
    apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
    intro a
    rw [map_add]
    unfold component
    rw [Model.coord_oe,Model.coord_oe,Model.coord_oe,←e,←f]
    exact (x.world v).M.wact.cut G cut _
  unfold component at eq
  rw [World.Tag,←eq]
  exact add_mem (left v G i ⟨by rw [h.left]; exact hc.1,q⟩)
    (right v G j ⟨p,by rw [h.right]; exact hc.2⟩)

theorem Overlap.batch (h : Overlap b l r) {x : Batch P K}
    (left : x.Tagged ι l m) (right : x.Tagged ι r m) :
    x.Tagged ι b m := fun a => h.tag (left a) (right a)

structure HalfBand (b c : Band) : Prop where
  short : c.b ≤ (3/2)*c.a
  length : b.ell ≤ 16*c.ell

private theorem tangent (b : Band) :
    (b.b - b.a)/b.b ≤ b.ell ∧ b.ell ≤ (b.b - b.a)/b.a := by
  rw [Band.ell,sub_div,sub_div]
  constructor <;> lcash only

private theorem length (b c : Band)
    (endpt : c.b ≤ 2*b.a) (span : (b.b-b.a)/2 ≤ c.b-c.a) :
    b.ell ≤ 16*c.ell := by
  apply (tangent b).2.trans
  lcash only [endpt,span,(tangent c).1]

open Filter Topology

theorem split_band (b : Band) (ratio : b.b ≤ 2*b.a)
    {ε : ℝ} (p : 0 < ε) (x : ℝ) :
    ∃ l r, HalfBand b l ∧ HalfBand b r ∧ Overlap b l r ∧
      l.ell + r.ell ≤ b.ell + ε ∧ (l.mu+r.mu)*x ≤ b.mu*(x+1) := by
  let l : Band := ⟨b.a,(b.a+b.b)/2,b.pos,by cash only⟩
  have mid : l.b = (b.a+b.b)/2 := rfl
  have m : (2/3)*b.b < l.b := by cash only [mid,ratio]
  have i : ∀ᶠ t in 𝓝 l.b, log l.b - log t < ε :=
    ((continuousAt_const.sub (continuousAt_id.log l.pos'.ne')).eventually
      (gt_mem_nhds (by simpa using p)))
  have j : ∀ᶠ t in 𝓝 l.b, (t⁻¹ - l.b⁻¹)*x < b.mu :=
    (((continuousAt_id.inv₀ l.pos'.ne').sub continuousAt_const).mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using b.mu_pos))
  obtain ⟨t,hi,⟨ht,he⟩,hf⟩ := (self_mem_nhdsWithin (a := l.b) (s := Set.Iio l.b)
    |> Eventually.and <| (((lt_mem_nhds m).and i).and j).filter_mono nhdsWithin_le_nhds).exists

  let r : Band := ⟨t,b.b,by cash only [ht],by cash only [hi,mid]⟩
  refine ⟨l,r,⟨?_,length b l ?_ ?_⟩,⟨?_,length b r ratio ?_⟩,⟨rfl,rfl,hi⟩,?_,?_⟩
  · dsimp only [l]; cash only [ratio]
  · cash only [ratio,mid]
  · dsimp only [l]; cash only
  · dsimp only [r]; cash only [ht]
  · dsimp only [r]; cash only [mid,hi]
  · rw [Band.ell_eq,Band.ell_eq,Band.ell_eq]
    dsimp only [l,r] at he ⊢
    cash only [he]
  · unfold Band.mu at hf ⊢
    dsimp only [l,r] at hf ⊢
    cash only [hf]

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
