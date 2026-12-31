module

public import OAI.NumberTheory.Langlands.BlochKato.ChannelProducer
public import OAI.NumberTheory.Langlands.Reel.Director
public import OAI.NumberTheory.Langlands.Reel.Stage.Anchors
public import OAI.NumberTheory.Langlands.BlochKato.Atom
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire
import OAI.NumberTheory.Langlands.Reel.Well
import OAI.NumberTheory.Langlands.Reel.Chorus.Spotlight

/-! # SR movie producer -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter BlochKato GlobalLanglandsGroup GaloisReciprocity
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

namespace Stage

lemma perch {C : Reel K} {D : Hub} {n m}
    {b : Stage (integers D.K) (AbsGal ℚ) n m} {u} (h : b.Centered u)
    {l} (t : Firm l (1 - b.V u)) {τ : C.Tint D n} {Y : C.Hidden D n m}
    (s : (b.onMask (.id ℚ)).Shows τ Y) (r : (b.onMask (.id ℚ)).Tracks C l) :
    b.Perch u l τ Y := by
  let e := fieldMask.toAbs (.id ℚ)
  have coe g : (e.symm g : AbsGal ℚ) = g := by
    change (ClosureHom.id ℚ).galMap g = g
    simp
  have V g : (b.onMask (.id ℚ)).V (e.symm g) = b.V g := congrArg _ (e.apply_symm_apply g)
  have O g : (b.onMask (.id ℚ)).O (e.symm g) = b.O g := congrArg b.O (e.apply_symm_apply g)
  refine ⟨h,t,fun k g => ?_,fun k g => ?_,fun k g g' he => ?_⟩
  · simpa only [coe,V] using s.V k (e.symm g)
  · simpa only [coe,O] using s.O k (e.symm g)
  · have a := r k (e.symm g) (e.symm g') (by rwa [coe,coe])
    simp only [V,O] at a
    exact ⟨a.1,congrArg (fun x => x.submatrix id (Sum.inr ∘ Sum.inr)) a.2⟩

end Stage

lemma mask_bot : (⊥ : GField).U = fieldMask (.id ℚ) := by
  rw [GField.toLField_bot,LField.U_bot]
  ext g
  change True ↔ _
  exact ⟨fun _ => ⟨g,by simp⟩,fun _ => trivial⟩

lemma regular {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {X : FRep (QpBar ℓ) (AbsGal ℚ)} (w : X.HasWeight ι (-1)) :
    ∃ g, LinearMap.det (1 - X.ρ g) ≠ 0 := by
  obtain ⟨v,h⟩ := Filter.Eventually.exists w
  refine ⟨v.gFrob,fun e => ?_⟩
  have m : 1 ∈ X.gFrobRoots v := by
    apply (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    rwa [Polynomial.IsRoot.def,LinearMap.eval_charpoly,map_one]
  have a : ‖ι 1‖ < 1 :=
    (h 1 m).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast v.one_lt_q) (by norm_num))
  simp at a

variable [PeriodRings] [LocalWDData] [GeoAPI] [Stabilizers K] [StabProjection K]
    [PrimeDistribution K] [HasLoc K] [Acquire K] [Weak K] [LiftAPI K] [CentralLaw K]
    [Roll.Input K]

theorem channel_production (stk : Stock K) (st : Studio) : ChannelProducer K := by
  intro O S r ℓ _ X ι gx sx wx m pos c ex li
  have lx := Weak.lift K (.id ℚ) ι gx
  have h := Acquire.matched gx sx wx lx.satake (lx.simple_iff.mpr sx) (lx.timeTrivial wx)
  obtain ⟨water⟩ := water ι
  obtain ⟨g,a⟩ := regular wx
  obtain ⟨z,d,b,e,t,c',x,y,coeq,maps⟩ :=
    ((h.screens stk st water rfl pos O ⊥ mask_bot).and
      (Chorus.sr water c gx ex li rfl g a)).exists
  obtain ⟨l,firm⟩ := Stage.exists_firm t.det
  obtain ⟨C,f,τ,Y,d₀,enc,sound,prod,sh,tr,p,mask,-⟩ := d b e l
  let B : Movie K X.dim m := ⟨C,_,f,τ,Y,d₀,enc⟩
  have ph := Stage.perch t firm sh tr
  obtain ⟨link,nn,atom⟩ := atom_focus_channel (Roll.Input.live r) gx wx sx sh.reads
    sound.tint.toArch p.char
  have native : B.Native ι c := by
    refine ⟨z.2.loc, x, y, c', z.2.isometry, z.2.arch, coeq, fun g => ?_⟩
    refine ⟨Chorus.O c' g, b.V g, b.O g, ?_, maps.V g,
      (maps.O g).trans (Chorus.stage_O ..), fun k => ⟨ph.V k g, ph.O k g⟩⟩
    intro h v s
    simp only [Chorus.O_apply, Chorus.C_sum]
  exact ⟨lx.satake, B,{
    toSound := sound
    weight := p.wt.trans (neg_neg _)
    mask := show C.mask.d = _ by rw [mask]; exact LField.d_bot
    pivot := ph.pivot
    anchors := Stage.Perch.anchors B sound prod.realizes ph
    nonneg := nn
    atom := atom
  },prod,z.2.res,link,native⟩

theorem sr_production (stk : Stock K) (st : Studio) : SRProducer K :=
  (channel_production stk st).forget

end OAI.NumberTheory.Langlands.Reel
