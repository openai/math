module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps.Show.LampsSold
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LampsBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Pose

/-! # Exchange including the varying version -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall Filter _root_.Topology

variable (R : Roster)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

theorem exchange [RetentionAPI] [UltraCharted R.k]
    [ChartDimAPI R.k] [SprayAPI R.toGround] [WingIsolation R]
    [RoomLaw R] [MeadowQP R.toGround] [Clearance R.toGround]
    [Soundness R] [ShellLaw] (bt : ButtonAPI) (pair : ButtonPairAPI) :
    Exchange R where
  fair := by
    intro S O _ σ _ Y D r F s₀ Z d H K P a rings still h C ct cr correct X _ W v cp pol
      ξ px ε pe b₀
    obtain ⟨L,δ,ba⟩ := Lamps.prepare K P a h still ct.pos ct.unique px
    obtain ⟨τ,nz,s,pol⟩ := pol
    obtain ⟨b,vb,lo,-⟩ := VG.between F.K (lt_add_one (max (max b₀ s) (2*δ)))
    obtain ⟨⟨lt,st⟩,deep⟩ := (by simpa only [max_lt_iff] using lo : (b₀ < b ∧ s < b) ∧ 2*δ < b)
    have pb : 0 < b := by linarith [ba.pos]
    choose f g using fun i => (L.shines i).anchor _ C
    choose p ok using fun i => pol (f i)
    let A : L.Show W cr b := ⟨v,cp,correct,fun i =>
      ba.cast v cp (by linarith) (by rw [sub_self,norm_zero]; positivity)
        i (f i) (g i) τ nz (p i) st (ok i)⟩
    obtain ⟨e,gap,ve,sold⟩ := Lamps.Show.sales L a rings px pe pb vb
    obtain ⟨E,ev⟩ := sold A
    exact ⟨_,_,lt,gap,vb,ve,E,ev.mono fun _ h => h.1⟩
  scale K P a rings still h t ht C₀ arr ξ px ε pe := by
    rename_i S O _ Y D r F s₀ Z d H
    obtain ⟨L,δ,ba⟩ := Lamps.prepare K P a h still ht arr px
    obtain ⟨b,vb,lo,-⟩ := VG.between F.K (lt_add_one (2*δ))
    have pb : 0 < b := by linarith [ba.pos]
    have deep : δ ≤ b/2 := by linarith
    obtain ⟨e,gap,ve,sold⟩ := Lamps.Show.sales L a rings px pe pb vb
    have small : Real.exp (-e) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
    refine ⟨b,e,e,pb,gap,?_⟩
    by_cases ref : ∃ (C : Scene S F) (ct : Y.Activation r C) (cr : Y.Crest ct),
      cr.Correct P ∧ (World.plain C).Compatible ct P ∧
      ‖ct.t - t‖ ≤ Real.exp (-e) ∧ C₀.TagsNear C e
    swap
    · exact .of_forall fun _ _ _ _ g k m n => (ref ⟨_,_,_,g,k,m,n⟩).elim
    obtain ⟨C,ct,cr,correct,cp,close,n⟩ := ref
    choose f g using fun i => (L.shines i).anchor _ C
    let A : L.Show (World.plain C) cr b := ⟨World.plain_valid,cp,correct,fun i =>
      ba.cast World.plain_valid cp deep (close.trans small)
        i _ (g i) 0 (fun i => i.elim) _ pb (World.booth_polar bt pair _)⟩
    obtain ⟨E,ev⟩ := sold A
    filter_upwards [ev] with j hj C' ct' cr' correct' cp' close' n'
    choose f' g' _ using fun i => Scene.tether_to C' (f i)
    let A' : L.Show (World.plain C') cr' b := ⟨World.plain_valid,cp',correct',fun i =>
      ba.cast World.plain_valid cp' deep (close'.trans small)
        i _ ((g i).tether (g' i)) 0 (fun i => i.elim) _ pb (World.booth_polar bt pair _)⟩
    apply hj.2 A'
    intro i x y hx hy
    exact ((g' i).pair (n.symm.trans n')
      (z:= (A.cast i).dial x ∘ Sum.inl) (w:= (A.cast i).dial y ∘ Sum.inl)
      (fun k => ((A.cast i).good hx).1 _) (fun k => ((A.cast i).good hy).1 _)).mp

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
