module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Pilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.FlapsProof

/-! # Masked seed with passive fills -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

variable {ι : Type*} {y : ℕ → S.QuakeShape}
  {U : UFrame ι} {r : Station ι l y} {A : Badges}
open _root_.Topology

lemma compact_lead (hr : r.Valid U A) (z : A.slots) (hz : A.slots = {z.val})
    (b : Badge) (hb : b ∈ A) (s : Bool) :
    ∃ T, IsCompact T ∧ (∀ t ∈ T, Ordered p (y z) s t) ∧
      ∃ B : ℝ, ∀ᶠ i in U.f, (r.s i).side b.col = s →
        (r.s i).color b.col ∈ T ∧ ‖(r.s i).color b.col‖ ≤ B ∧ |(r.s i).score b| ≤ B := by
  by_cases e : r.s0.side b.col = s
  · subst s
    have eq : b.slot = z.val :=
      Finset.mem_singleton.mp ((congrArg (b.slot ∈ ·) hz).mp (Finset.mem_image_of_mem _ hb))
    have ord : Ordered p (y z) (r.s0.side b.col) (r.s0.color b.col) := by
      rw [← eq]
      exact hr.strict b hb
    obtain ⟨T,comp,mem,sub⟩ := exists_compact_subset (ordered_open ..) ord
    refine ⟨T,comp,fun _ h => sub h,max ‖r.s0.color b.col‖ |r.s0.score b| + 1,?_⟩
    filter_upwards [(hr.s.color b hb) (mem_interior_iff_mem_nhds.mp mem),((hr.s.color b hb).norm.max
      (hr.s.score b hb).abs).eventually (ge_mem_nhds (lt_add_one _))]
      with i h k _ using ⟨h,max_le_iff.mp k⟩
  · exact ⟨∅,isCompact_empty,by simp,0,(hr.s.side b hb).mono
      (fun _ side h => (e (side.symm.trans h)).elim)⟩

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
variable [HaveKinematics] [Plaque.Tiling] [Supply]

lemma Season.painter (S' : Season f l) : f.Painter l := by
  intro shape ord s v hv T hT ho
  have vp := (ClockData.mem_dropCone.mp hv).pos
  obtain ⟨g,hg,U₀,_,zero,ch⟩ := chamber l hv (le_refl 0)
  obtain ⟨j,hj,wide⟩ := pass S'.clarity S'.radial 0 hg hT ho vp
  refine ⟨j,hj,?_⟩
  intro I U y r A hr z only shape' b₀ h₀ b' h' tight a b c ε e ha hb hc hj hε _ he
    n τ _ mask loss low
  subst shape
  obtain ⟨δ,hd,half,le⟩ := delta hε
  obtain ⟨T₀,hT₀,ho₀,E,runs⟩ := compact_lead hr z only b₀ h₀ s
  obtain ⟨_,_,lead⟩ := pass S'.clarity S'.radial 0 hg hT₀ ho₀ vp
  obtain ⟨cost,hcost,fire⟩ := foundry S'.ok S'.hh S'.axis S'.trade S'.sh (r.x b₀)
    vp hg ha hb hc.le hd half le
  obtain ⟨fee,hfee,tables⟩ := Port.table (S'.sh.flaps S'.ok l.kinematics S'.hh) hr
    (ordered_open p) hd
  let budget' := budget v a (cost * fee)
  let area := ∑ i, (Offset.Haar S.n F S.b).real (mask i)
  refine ⟨max 1 (budget' * area),lt_max_of_lt_left zero_lt_one,?_⟩
  let Q := f.gears S.chassis
  have μ := landed hr ⟨b₀,h₀⟩
  filter_upwards [μ.eventually (fire n E mask), μ.eventually (lead (r.x b₀) n),
    μ.eventually (wide (r.x b') n), μ.eventually (Micro.wrap he),
    μ.eventually (Micro.wrap (mul_pos hcost hfee)), μ.eventually (trunc 1),
    μ.eventually (Micro.le_shoe budget'), tables n,runs,tailwind hr Q ⟨b₀,h₀⟩,
    lot hr hd, preflight hr S'.ok S'.clarity n]
    with i fire lead wide we cheap tr bud tables runs wind lot clear
  dsimp only
  intro fast side₀ side col same
  rw [← same]
  intro C _ _ _ _ _ _ _ D hD W w₀ w₁ P eq snug u hu cold X extra earned earn paint
  obtain ⟨V,rfl,valid⟩ := S'.rig.represented hD
  have rank := S'.rank valid
  let w : Port r A := ⟨i,z,only,⟨b₀,h₀⟩,fast⟩
  have chamber := ch w.q rfl ⟨le_rfl,.inl ord⟩ u (by simpa [zero ord])
  obtain ⟨t₀,hE,hscore⟩ := runs side₀
  obtain ⟨pass₀,-⟩ := lead hD rfl _ t₀ chamber
  obtain ⟨M,⟨kiln⟩⟩ := fire hD chamber hE pass₀ hscore P eq snug loss low
  obtain ⟨pass,power⟩ := wide hD rfl _ col chamber
  obtain ⟨table⟩ := tables w rfl _ hD
  let H : Glider (w := w) f M.roller g n ε cost fee V.vox W :=
    { wide := ⟨_,h'⟩
      fast := same.symm
      side := side
      tight := tight
      primary := side₀
      color := rfl
      kiln := kiln
      table := table
      crew := Pass.crew (k := ⟨0,Nat.zero_lt_of_lt tr⟩) (j := ⟨_,tr⟩) (multi := true)
        pass w₀ w₁ (fun _ => Nat.zero_ne_one) (power _ (hb.trans (hc.trans hj))) (cold tr)
      wrap := ⟨kiln.wrap.tile,cheap,bud,kiln.wrap.area,kiln.wrap.density,
        w.wind_pos _,wind w rfl rfl⟩
      lot := lot W
      rank := fun a x hx => rank.rk_hands _ _ _ (fun j _ => (clear a hD x hx j).1) }
  have area' : (∑ i, (P i).area) = area := by simp [area,SeedPatch.area,eq]
  exact H.painted valid rank earn we paint (by rw [area']; exact le_max_right ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
