module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Inquill
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-! # Multi-patch seed -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

lemma quota {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∀ᶠ m in Micro.growing, ∀ (b : TrimBits) (score : ℝ), |score| ≤ B →
      (1-δ) * b.quota m score ≤ b.lot m score := by
  filter_upwards [Micro.giant,Micro.wrap hd,lot_bound B] with m hm wd h b score hs
  exact (le_div_iff₀ (b.quota_pos m score)).mp
    ((sub_le_sub_left (by growth [hm,wd]) _).trans (h b score hs))

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
variable [HaveKinematics] [Plaque.Tiling] [Supply]

lemma Season.chronicle (S' : Season f l) : f.Chronicle l := by
  intro y s x k T hT ho toll ht v hv
  have vp := (ClockData.mem_dropCone.mp hv).pos
  obtain ⟨g,hg,U,hU,zero,ch⟩ := chamber l hv ht.le
  obtain ⟨j,hj,access⟩ := pass S'.clarity S'.radial k hg hT ho vp
  refine ⟨_,mul_pos hj x.width_pos,U,hU,zero,?_⟩
  intro a b c ε ha hb hc hj' he
  obtain ⟨δ,hd,half,le⟩ := delta he
  obtain ⟨cost,pos,fire⟩ := foundry S'.ok S'.hh S'.axis S'.trade S'.sh x
    vp hg ha hb hc.le hd half le
  refine ⟨budget v a cost,budget_pos vp pos,?_⟩
  intro n τ _ mask B
  obtain ⟨M,-,bound,-⟩ := clock_bound hT vp
  filter_upwards [access x n,fire n (max M B) mask,trunc k,quota hd B] with
    m acc fire hk quota C _ _ _ _ _ _ _ D hD q shape toll P mask snug t ht u hu
    j' multi sep cold bits scan wk wj score hs

  obtain ⟨V,rfl,valid⟩ := S'.rig.represented hD
  have chamber := ch q shape toll u hu
  obtain ⟨pass,power⟩ := acc hD shape t ht chamber
  obtain ⟨A,⟨K'⟩⟩ := fire hD chamber ((bound t ht).1.trans (le_max_left ..)) pass
    (hs.trans (le_max_right ..)) P mask snug (fun _ => 0) (fun _ => ha.le)
  exact K'.ink valid (S'.rank valid) (fun _ => rfl)
    (Pass.crew (k := ⟨k,hk⟩) pass wk wj sep (power a (hb.trans (hc.trans hj'))) cold)
    scan (quota bits score hs)


lemma Season.inquill (S' : Season f l) (ice : Rates.Icing f.has l) : f.Inquill l := by
  intro y n B
  obtain ⟨hood,e,ice⟩ := ice n B
  refine ⟨_,e,?_⟩
  intro s x k k' N T hT ht toll htoll v hv
  have ho t h := (ht t h).1
  obtain ⟨g,hg,vp⟩ := (ClockData.mem_dropCone.mp hv).exists_gt
  obtain ⟨j,hj,U,hU,zero,h⟩ := S'.chronicle y s x k hT ho toll htoll v hv
  obtain ⟨j',hj',ice⟩ := ice y s T hT ho x k' N g hg
  refine ⟨_,lt_min hj hj',_,hU,zero,?_⟩
  intro a b c ε ha hb hc cj he
  obtain ⟨cj,cj'⟩ := lt_min_iff.mp cj
  obtain ⟨cost,pos,h⟩ := h ha hb hc cj he
  refine ⟨cost,pos,?_⟩
  intro r τ _ card sep mask V hV score
  filter_upwards [trunc k',h (max n r) mask score,
    ice c ⟨ha.trans (hb.trans hc),cj'⟩ r V hV]
    with m hk h ice C _ _ _ _ _ _ _ D hD q shape toll P mask snug apart t tT u hu
  have hi := ice shape hk t tT (ht t tT).2 u (hU.trans_lt hu) v P card
    (fun i => ⟨(snug i).center _,(snug i).addr,fun _ _ h => (snug i).span _ h _⟩)
    (fun i => (P i).clings (S'.axis q).toAhead (hU.trans_lt hu) hg (fun j => (vp.pos j).le)) apart
  have st i : (P i).Snug (max n r) (max n r) Set.univ :=
    ⟨fun _ => ((snug i).center _).weaken (by exact_mod_cast le_max_left n r),
     fun _ h => S.levels.subset (le_max_right ..) ((snug i).addr _ h),
     fun _ _ _ _ => Set.mem_univ _⟩
  have hh := h D hD q shape toll P mask st t tT u hu ⟨k',hk⟩
  rcases sep with ne|sub
  · exact hh true (fun _ => ne) (hi _ (.inl rfl) D hD)
  · exact hh false (by simp) (hi _ (.inr sub) D hD)

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
