module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Curve

/-!
# Caps as deposit prices

Using finitely many residual centers, shrink the radius so that
any center met at all is also met by some string through the full
radius.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply Custodian PIT Wall Iris
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

private def peg (h : Hill l) (y : h.shape.Coast) (r : ℝ) : Prop :=
  ∃ x : h.scene.Strings, Scene.CrossNear (r • h.w) x (y.radio l.field)

private lemma pegs (h : Hill l) {c : Set h.shape.Coast} (hc : c.Finite) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ c, (∃ t > 0, peg h y t) → ∃ t ≥ r, peg h y t := by
  have one (y : h.shape.Coast) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (∃ t > 0, peg h y t) → ∃ t ≥ r, peg h y t := by
    by_cases h : ∃ t > 0, peg h y t
    · obtain ⟨t,ht,e⟩ := h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht)] with r hr _
      exact ⟨t,hr,e⟩
    · exact Eventually.of_forall (fun _ e => (h e).elim)
  exact (Eventually.and (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)
    ((eventually_all_finite hc).mpr (fun _ _ => one _))).exists

variable {s : Spire l} {a : Airspace s}

private lemma contact_iff (ha : a.Valid) (t : ℝ) (x y : (shore a).scene.Strings) :
    (shore a).scene.Near (t • (shore a).w) x y ↔
      s.q.Contact s.w t (x ()) (y ()) := by
  have e : (t • (shore a).w) () = fun v => (s.q.arr false).boxSpeed p s.w v * t := by
    funext v
    change t * (a.fan.depths 1 () v) = _
    rw [← ha.speed]
    unfold Fan.depths
    ring
  exact ⟨fun h => by have k := h (); rw [e] at k; exact k,
    fun h ⟨⟩ => by rw [e]; exact h⟩

private def path (h : Hill l) (b : h.Well) (j : ℝ) (t : ℝ) : Fee h.Site :=
  Iris.badge (j*t) fun x => b.Hit (h.strings x) (h.label x) t

private lemma well_tick {h : Hill l} {b : h.Well} {j} (hj : 0 ≤ j) (hb : b.Valid) :
    Tick b.cap (path h b j) (j • h.well b) := by
  have zero (x) := hb.height_nonneg (h.strings x) (h.label x)
  constructor
  · intro x
    change _ ≤ j * _
    rw [path, Iris.badge]
    split
    · rename_i hit
      exact mul_le_mul_of_nonneg_left (hb.le_height le_rfl hit) hj
    · exact mul_nonneg hj (zero x)
  · intro x c hc
    rcases lt_or_ge c 0 with hc'|hc'
    · refine ⟨0,⟨le_rfl,hb.cap_pos.le⟩,?_⟩
      simpa only [path,Iris.badge,mul_zero,ite_self] using hc'
    change c < j * (h.well b x) at hc
    have pos : 0 < j := hj.lt_of_ne (by rintro rfl; rw [zero_mul] at hc; exact hc.not_ge hc')
    obtain ⟨t,lo,hi⟩ := exists_between ((div_lt_iff₀' pos).mpr hc)
    have ht := (div_nonneg hc' hj).trans lo.le
    refine ⟨t, ⟨ht,hi.le.trans (hb.height_le ..)⟩, ?_⟩
    rw [path,Iris.badge,ite_eq_left (hb.hit ht hi)]
    exact (div_lt_iff₀' pos).mp lo
  · refine ⟨j, fun x u v hu uv _ => ?_⟩
    have low : 0 ≤ path h b j u x := by
      rw [path,Iris.badge]; split
      · exact mul_nonneg hj hu
      · exact le_rfl
    rw [path,Iris.badge]
    split
    · rename_i hit
      rw [path,Iris.badge,ite_eq_left (hb.hit_mono uv hit)]
      exact le_of_eq (by ring)
    · exact add_nonneg low (mul_nonneg hj (sub_nonneg.mpr uv))

private lemma canal_peg {b : (shore a).Well} (ha : a.Valid) (hb : b.Valid)
    (eq : b.w = (shore a).w) {j} (hj : 0 ≤ j)
    (fit : (∃ t > 0, peg (shore a) b.y t) → ∃ t ≥ b.cap, peg (shore a) b.y t) :
    Canal s id (fun _ _ => True) 0
      (fun t x => b.Hit ((shore a).strings x) ((shore a).label x) t)
      j b.cap (path (shore a) b j) where
  speed := hj
  cheap := ⟨le_rfl,0,fun _ => le_rfl⟩
  formula _ _ _ := by rw [Pi.zero_apply,zero_add]; rfl
  fixed _ _ _ := rfl
  axis t ht x hit := by
    obtain ⟨k,ku,near⟩ := hit
    rw [eq] at near
    obtain ⟨w,hw,m,hm⟩ := fit ⟨t,ht.1,_,near⟩
    have pins {v} (hv : v ≤ b.cap) := hm.mono (show v • (shore a).w ≤ _ from
      eq ▸ hb.depth_mono (hv.trans hw))
    let : MulAction (l.roster Unit).JAll (shore a).scene.Strings := (shore a).scene.stringAction
    refine ⟨(k • m) (), ?_, ?_⟩
    · have n := ((pins ht.2).trans near.symm).near.smul k
      rw [smul_inv_smul] at n
      exact (contact_iff ha ..).mp n
    · intro r hr y _ he hy
      refine ⟨k, ?_, ?_⟩
      · rw [show (shore a).label y = (shore a).label x from funext (fun _ => he.symm)]
        exact ku
      · rw [eq]
        have n := ((contact_iff ha r (k • m) ((shore a).strings y)).mpr hy).smul k⁻¹
        rw [inv_smul_smul] at n
        exact n.crossNear.symm.trans (pins hr.2)

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}
  {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {M : Machine I} {q : Lamps M} {h : Holders q} {b : Books h.gears}
  {P : Parade H t b}
  {U : UFrame I} {D : Deck U} {z : Booklet h b s.q.Pair} {f : Face}

lemma pledge (bas : Bases H l) (bends : Bends H l)
    (side : Bool) (stays : s.Stays t.venue)
    (g : P.Prints f {s.slot side} (fun e => stays.single side (by simp [e])) z)
    (ready : P.Ready D) (ha : a.Valid) :
    ∀ c, c.Finite → ∃ r : ℝ, 0 < r ∧ Mist D f z ((shore a).Pledge c r) := by
  intro c hc
  obtain ⟨r,hr,h⟩ := pegs (shore a) hc
  refine ⟨r,hr,?_⟩
  rintro _ _ - - ⟨b,hb,hy,eq,le,j,hj,rfl,rfl⟩
  have cn := canal_peg ha hb eq hj (fun e => by
    obtain ⟨_,l,p⟩ := h _ hy e
    exact ⟨_,le.trans l,p⟩)
  filter_upwards [moon bas bends g ready ha cn hb.cap_pos.le
    (fun e => ⟨_, onSlot_single stays side _⟩)] with i hi α hα
  obtain ⟨o,e,c,w,m⟩ := hi _ hα
  have tic := well_tick hj hb
  change (reg D z i α).gain _ _ = 0
  rw [g.reg_day o hα]
  exact w.gain_sup_zero m.last (Gold.tick m.pos m.cheap tic) (m.tick tic)

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
