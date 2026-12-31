module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Aperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Chill
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray.Placement
import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc

/-!
# Unary income through fixed footprints

For ordinary slots we reserve two workers at the one badge.
The joint tray chill uses one, with aperture threshold through
all glints. Chronicle uses the other to print witnesses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}


open FieldSetup Drift Aperture

structure Seeds (f : Fleet R p) (l : S.Scope p) : Prop where
  ok : S.OkLie
  ahead (q : l.Quake) : q.Ahead
  chill : Rates.IcingPlus f.has l
  print : f.Chronicle l

private lemma colors (o : (h.y h.j).Ordinary) {z} (hz : z ∈ h.A) :
    ∃ T, IsCompact T ∧ (∀ t ∈ T, Ordered p (h.y h.j) false t) ∧
      ∀ᶠ i in u.U.f, h.color z i ∈ T := by
  have mem : Ordered p (h.y h.j) false (h.r.s0.color z.col) := by
    have ht := h.valid.strict z hz
    rw [h.here hz] at ht
    unfold Ordered
    revert ht
    cases h.r.s0.side z.col
    · exact id
    · rw [o]
      exact id
  obtain ⟨T,c,n,s⟩ := exists_compact_subset (ordered_open ..) mem
  exact ⟨T,c,fun _ t => s t, (h.valid.s.color _ hz).eventually (mem_interior_iff_mem_nhds.mp n)⟩


private lemma placements (o : (h.y h.j).Ordinary) (m : Radial h) :
    ∀ᶠ C in 𝓝[>] (0:ℝ), ∀ᶠ i in u.U.f, ∃ P, Fits m i C P := by
  obtain ⟨d,p,n⟩ := TagSynch.residual h.q.tag
  filter_upwards [Ioc_mem_nhdsGT p] with C cp
  have e : ∀ᶠ i in u.U.f, TagSynch d (h.venue i).tag h.q.tag :=
    eventually_all.mpr (fun _ => h.valid.v h.j h.mem _ d)
  filter_upwards [e] with i ei
  exact Tray.exists_placed (q:=h.venue i) (s:=false) (h:=h.legal.neutral false) m.r
    (Scope.Quake.ordinary_complete o) cp.1 ((ei.trans n).mono cp.2)


variable [HaveLocale] [Serre.Available.{0}]

lemma Spark.radius (sp : h.Spark) (sd : Seeds f l) : h.Radius := by
  intro Q flash m clean
  refine ⟨w h,slow h,?_⟩
  obtain ⟨z,fz,_,pers⟩ := flash.fastest
  have hz : h.A = {z} := by
    obtain ⟨z',hz'⟩ := sp.one
    exact (Finset.mem_singleton.mp (hz' ▸ fz.1)).symm ▸ hz'
  obtain ⟨k,_,inK⟩ := pers 0
  obtain ⟨k',kk',inK'⟩ := pers (k+1)
  have big := h.valid.flight.big _ fz.1
  have miclim : Tendsto (fun i => h.r.micro i z) u.U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr big
  obtain ⟨T,compact,ord,col⟩ := colors sp.ord fz.1
  obtain ⟨n,level⟩ := m.r.eventually_level.exists
  obtain ⟨V,spaced⟩ := clean.tray
  obtain ⟨j,jp,chilled⟩ := chill sd.chill (a:=h.y h.j) (s:=false)
    (h:=h.legal.neutral false) clean.apart compact ord k'
  let x := h.r.x z
  obtain ⟨g,gp,U,_,hU,published⟩ :=
    sd.print _ _ x k compact ord 1 one_pos _ (cone h)
  obtain rfl := hU sp.ord

  let R := |h.r.s0.score z| + 1
  have scores : ∀ᶠ i in u.U.f, |h.score z i| ≤ R :=
    (h.valid.s.score _ fz.1).abs.eventually (ge_mem_nhds (lt_add_one _))
  let N := Fintype.card m.r.ι + 1
  have roomcap : ∀ᶠ t in 𝓝[>] (0:ℝ), t * N ≤ j * (1/2) * x.width :=
    mem_nhdsWithin_of_mem_nhds <|
      (continuous_id'.mul continuous_const).continuousAt.eventually
        (ge_mem_nhds (by simpa using (by positivity : 0 < j * (1/2) * x.width)))
  filter_upwards [roomcap,Ioo_mem_nhdsGT gp] with t tn ht
  filter_upwards [placements sp.ord m, Ioc_mem_nhdsGT one_pos] with C placed hC
  refine Radial.Ray.gain ?_ (width h) ht.1 hC.1
  intro a b c ε ap ab bc ct ep
  obtain ⟨budget,_,book⟩ := published ap ab bc (ct.trans_lt ht.2) ep
  refine ⟨budget,_,Radial.reaches sd.ok sp.ord clean (slow h) hC.1 hC.2,?_⟩
  have cp := (ap.trans ab).trans bc
  have cost := (mul_le_mul_of_nonneg_right ct (Nat.cast_nonneg N)).trans tn
  filter_upwards [miclim.eventually (book n (fun j => (m.r.foot j).mask) R),
      miclim.eventually (chilled (by positivity) cp cost (Nat.succ_pos _)
        spaced (Nat.le_succ _)), placed, big.trunc.eventually (eventually_gt_atTop k'),
      col,scores,u.v.wide (C*c)]
    with i issue nip fit trunc color score wide

  rw [u.width,one_mul] at wide
  obtain ⟨P,gP⟩ := fit
  have ahead := sd.ahead (h.venue i)
  refine glint hz i (fun y => tune_ord sp.ord z y _ false)
    ?_ ?_ (room gP ahead) (mul_le_mul_of_nonneg_left bc.le hC.1.le) wide
  · refine issue _ (u.has i) _ rfl ⟨zero_le_one,.inl sp.ord⟩ _ gP.mask (gP.snug level)
      _ color C hC.1 ⟨k',trunc⟩ true (fun _ => Nat.ne_of_lt kk') ?_ _
      rfl inK inK' _ score
    exact nip ahead trunc _ color gP hC.1 (Aperture.lower h) _ (u.has i)
  · exact Finset.sum_congr rfl fun _ _ => gP.area _

end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
