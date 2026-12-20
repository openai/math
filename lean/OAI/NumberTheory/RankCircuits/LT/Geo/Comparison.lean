module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Gauge
public import OAI.NumberTheory.RankCircuits.LT.Geo.Total
public import OAI.NumberTheory.RankCircuits.LT.Geo.Hasse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

namespace Side

variable (s : Side t K)

theorem record {a} (ground : FloorAt K a) {q δ} (sol : s.Solves q δ)
    {f : C_c(G, ℂ)} (lev : Leveled f) (m : Step) :
    ∀ᶠ S in atTop,
      Continuous (radial q S) ∧
      (∃ w, Curtain (lattice q S a) w) ∧
      ∀ w, Curtain (lattice q S a) w →
        Integrable (s.page a f (q,m)) (room K a) ∧
        Radial Measure.haar (radial q S)
          (fun p => (∫ z, w z ∂Measure.haar) * s.gauge S a m f p)
          (s.contribution a f (q,m)) := by
  obtain ⟨C,compact,n,supp⟩ : ∃ C, IsCompact C ∧ C ∈ 𝓝 (Ade.diagG δ) ∧
      Function.support (shift a m f) ⊆ C := by
    obtain ⟨U,c,h⟩ := exists_compact_mem_nhds (Ade.diagG δ)
    exact ⟨_,c.union (shift a m f).hasCompactSupport,mem_of_superset h subset_union_left,
      (subset_tsupport _).trans subset_union_right⟩
  obtain ⟨D,hd,cover⟩ := s.capture ground sol compact
  filter_upwards [scope_zone K,s.ribbon sol,s.line_range q a,
      scope_level (lev.shift a m),scope_large compact,scope_large hd,scope_small _ n]
    with S z rib range level hC hD small
  have moves x := s.orbit_scope S (hC (mem_of_mem_nhds n)) (x := x)
  have o1 := s.head_orbit S δ 1
  rw [orbit,whirl_one,map_one] at o1
  rw [o1] at small
  have := z.haar Measure.haar
  obtain ⟨ex,apply⟩ := z.density (μ := Measure.haar) Measure.haar (rib _)
    (s.line_thin ground q) (release q S) (release_injective q S) range
    (s.line_lat q S a) (s.stab sol a) moves (s.head_orbit S δ)
    (shift a m f) level (supp.trans hC) hd hD cover supp small
  refine ⟨(rib Measure.haar).rad_cont,ex,fun w hw => ?_⟩
  obtain ⟨g,hg,r⟩ := apply w hw
  obtain ⟨int,e⟩ := s.turn_page f ground sol g hg
  rw [e]
  exact ⟨int,r⟩

theorem trace {a} (ground : FloorAt K a) {f : C_c(G, ℂ)} (lev : Leveled f)
    (esc : ∀ x, f x ≠ 0 → Escapes (s.cast x)) :
    HasSum (s.contribution a f) (Kernel.tr a (Ade.mapG s.σ) f) := by
  apply s.collect f ground esc
  rintro ⟨q,m⟩
  by_cases h : ∃ δ, s.Solves q δ
  · obtain ⟨δ,sol⟩ := h
    obtain ⟨_,_,⟨w,hw⟩,app⟩ := (s.record ground sol lev m).exists
    exact (app w hw).1
  · exact (s.missing a f h m).1

theorem compare_contribution [CFT.Global] {a : ℝ}
    (ground : FloorAt E a) (further : FloorAt F (t.d*a))
    {A B} (matchup : t.Matches A B)
    {f : C_c(GL2 (Ade E), ℂ)} {g : C_c(GL2 (Ade F), ℂ)}
    (hf : A.Has f) (hg : B.Has g) (lf : Leveled f) (lg : Leveled g)
    (l) :
    (down t).contribution (t.d*a) g l = t.d * (up t).contribution a f l := by
  obtain ⟨q,m⟩ := l
  have d := (down t).record further (solves_down q) lg m
  by_cases h : ∃ δ, (up t).Solves q δ
  · obtain ⟨δ,sol⟩ := h
    have u := (up t).record ground sol lf m
    obtain ⟨S,⟨c,_,ad⟩,_,⟨w,hw⟩,au⟩ := (d.and u).exists

    have : NeZero t.d := ⟨t.prime.ne_zero⟩
    obtain ⟨v,hv,e⟩ := lattice_transfer q S a t.d hw Measure.haar
    refine (ad v hv).2.unique (((au w hw).2.scale t.d).congr ?_) c
    intro p hp
    rw [e,gauge_same S a m matchup hf hg hp,mul_assoc]
  · obtain ⟨r,no⟩ := not_forall.mp (mt (hasse q) h)
    obtain ⟨S,⟨c,⟨v,hv⟩,ad⟩,hS⟩ := (d.and (eventually_finset_mem_atTop r)).exists
    obtain ⟨_,hu,e⟩ := (up t).gauge_missing S a m no hS f
    rw [((up t).missing a f h m).2,mul_zero]
    refine Radial.eq_zero ((ad v hv).2.congr_near hu ?_) c
    intro p hp sp
    rw [← gauge_same S a m matchup hf hg hp,e p sp,mul_zero]

theorem twist_down (t : Flight F E) : ⇑(Ade.mapG (down t).σ) = id := by
  funext x
  rw [show (down t).σ = RingHom.id _ from rfl]
  ext : 1 <;> exact Geo.map_id _

end Side

open Side

theorem law [GroundFloor] [CFT.Global] : Law := by
  constructor
  intro F E _ _ _ _ t A B f g a ha matchup hf hg levelUp levelDown escUp escDown
  let f' : C_c(_, ℂ) := ⟨⟨f,hf.cont⟩,hf.compact⟩
  let g' : C_c(_, ℂ) := ⟨⟨g,hg.cont⟩,hg.compact⟩
  have lf : Leveled f' := leveled hf levelUp
  have lg : Leveled g' := leveled hg levelDown
  have ground := floorAt E ha
  have further := floorAt F (mul_pos (Nat.cast_pos.mpr t.prime.pos) ha)
  have u := (up t).trace ground lf (by rw [cast_up]; exact escUp)
  have d := (down t).trace further lg (by rw [cast_down]; exact escDown)
  rw [twist_down] at d
  rw [funext (compare_contribution ground further matchup hf hg lf lg)] at d
  exact d.unique (u.mul_left (t.d : ℂ))

end OAI.NumberTheory.RankCircuits.LT.Geo
