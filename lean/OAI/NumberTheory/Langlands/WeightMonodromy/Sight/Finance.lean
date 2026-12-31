module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Spoke
public import OAI.NumberTheory.Langlands.GradingNormal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Assembly
public import OAI.NumberTheory.Langlands.Panel.PanelLeft
import Mathlib.Tactic.FieldSimp

/-!
# From funded cell to chamber

Masks, independent of the raw copy by the Cell invariant,
supply pads after normalizing lengths. Funding gives the requested
transfer in normalized terms, i.e., lens Jensen. To get views on an
assembled diagram we must project the windows along passive and local
functors, and transport along clocks to hit arbitrary window bases.
See `Projection.chamber`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic
open scoped Ac

section Jensen

variable {Ω Ξ I : Type} {n : I → ℝ} {R S : AR n}
  {P : AR.Passive (Ω × Ξ) R S} {L : Panel.Law (Ω × Ξ)}
  {d : S.Stationary} {v : I} {x : R.C}
  {T : GradeSys.{0}} {M : Signals Ω T} (C : Cell P d v x M)

variable {G : Type} {H : ℝ}
variable {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {B : Bank T Key} {ρ : Gp p → G}

theorem Cell.Funded.jensen [Mul G]
    {C} {mask : Marker G → Sb (R.gen x)}
    {spot : Marker G → (w : PosReal) → Win.Raw (R.win v x) w}
    (h : Cell.Funded (P := P) (d := d) (M := M) C B ρ mask spot)
    (Q : Win.UnitScale (d.clock v (P.row x)) H)
    (L : Lens T Q.S G H)
    (hplain : L.plain = Q.plain C.page)
    (hslot : ∀ m w, (L.pad m).slot w = Q.win w (leftRaw P v x (R.sp v (mask m) 0 w)))
    (hspot : ∀ m w, L.spot m w = Q.win w (leftRaw P v x (spot m w))) :
    L.Jensen ρ B := by
  have hw (w z) : L.plain.copy w z = Q.win w (C.page.map w z) := by rw [hplain]; rfl
  intro d q hcl w v hrat N hN ms hm keys
  let r : Slate G Key := ⟨d, q, w, v, N, ms, keys, hcl, hrat, hN, hm⟩
  obtain ⟨s, F, hM, hT⟩ := h r
  show ∃ t : Samples r.q, ∃ F' : Q.S.Flow r.w r.v t.sample, Consigns L ρ B r.N r.ms r.keys t F'
  refine ⟨s.samples, Q.flow F, ?_, ?_⟩
  · intro m hmr
    simp only [hspot, hslot]
    erw [Q.flow_win]
    apply le_of_mul_le_mul_left _ (mul_pos r.v.property Q.pos)
    rw [Q.gap_win]
    refine (hT m hmr).trans ?_
    unfold Marker.share
    exact le_of_eq (by field_simp [Q.pos.ne'])
  · intro k hk t ht a
    simp only [hw]
    erw [Q.flow_win]
    exact congrArg _ (hM k hk t ht a)

/-- Generic masks and window spots, at length-normalized rate. -/
structure Mask (R : AR n) (v : I) (x : R.C) (G : Type) where
  shade : Marker G → Sb (R.gen x)
  spot (m : Marker G) (w : PosReal) : Win.Raw (R.win v x) w
  le (m w) : spot m w ≤ R.sp v (shade m) 0 w
  bound (m) : rk (shade m) ≤ m.mass

namespace Cell

variable (Q : Win.UnitScale (d.clock v (P.row x)) H) (K : Mask R v x G) (hp : P.Valid L)

def maskPad (m : Marker G) : GradeSys.Pad (Q.plain C.page) :=
  Q.pad C.page
    (S := fun a b => P.winSub v (R.sp v (K.shade m) a b))
    (s := rk (K.shade m))
    (by
      have hg := S.sp_strict v (P.genSub (K.shade m))
      rw [hp.genSub_sb, one_mul] at hg
      simp only [hp.sp]
      exact hg)
    (Length.sb_nonneg _ _)
    (by
      simp only [hp.sp]
      exact d.move_sp v _)
    (C.mixed _)

def lens : Lens T Q.S G H where
  plain := Q.plain C.page
  pad := C.maskPad Q K hp
  spot m w := Q.win w (leftRaw P v x (K.spot m w))
  le m w := (Q.win w).monotone (P.winSub_mono (K.le m w))
  ratio_le m := div_le_div_of_nonneg_right (K.bound m) Q.pos.le
  mass := C.page.mass

theorem lens_jensen [Mul G] (h : C.Funded B ρ K.shade K.spot) :
    (C.lens Q K hp).Jensen ρ B :=
  h.jensen Q _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

end Cell

end Jensen

open Restr

namespace Projection

variable {Ω Ξ V A G I : Type} [Fintype V] [Fintype A]
  {n : I → ℝ} {R S : AR n} {e : V → I}
  {P : AR.Passive (Ω × Ξ) R S} {L : Panel.Law (Ω × Ξ)}
  {W : World V A G} {K : Kit R e A G} {D : Assembly K P} {rate : ℝ}

variable (hD : D.Valid W rate) {v : V} {x : R.C} {a b : ℝ}

/-- Assemble extended window. -/
def project (v x a b) :
    RankHom (Sb (XP P (e v) x a b))
      (Sb (D.panel.J (D.s v (R.win (e v) x a b)))) :=
  (rebaseRH (hD.scales' v) ((D.iso v).app _)).comp (rewind P _ _ _ _)

theorem project_eq (u : Sb (XP P (e v) x a b)) :
    project hD v x a b u =
      (D.s' v).rebase ((D.iso v).app _) (rewind P (e v) x a b u) := rfl

theorem project_spoke (u : Sb (XP P (e v) x a b)) (g : Panel.Gen (Ω × Ξ)) :
    project hD v x a b ((spoke P (e v) x g a b).push u) =
      ((D.panel.action g).app _).push (project hD v x a b u) := by
  rw [project_eq, project_eq, rewind_spoke]
  exact (hD.scales' v).exact.rebase_push (hD.intertwine v g _) _

theorem project_range (hp : P.Valid L) {Z : R.L (e v)} (f : Mor Z (R.win (e v) x a b)) :
    project hD v x a b (P.winSub (e v) f.range) =
      (D.panel.J.map ((D.s v).map f)).range := by
  rw [project_eq, rewind_winSub, (hp.loc _).exact.sub_range]
  exact (hD.scales' v).exact.rebase_range ((D.iso v).natural f)

variable {H : ℝ} {d : S.Stationary}
  (Q : Win.UnitScale (d.clock (e v) (P.row x)) H)
  (t : ℝ) (w : PosReal)

def projectAt :
    RankHom (Sb (XP P (e v) x 0 w))
      (Sb (D.panel.J (D.s v (R.win (e v) x (0+t) (w+t))))) :=
  (project hD v x _ _).comp (transport d t _ _ 0 w)

theorem projectAt_spoke (u : Sb (XP P (e v) x 0 w)) (g : Panel.Gen (Ω × Ξ)) :
    projectAt (d := d) hD t w ((spoke P (e v) x g 0 w).push u) =
      ((D.panel.action g).app _).push (projectAt (d := d) hD t w u) := by
  change project hD _ _ _ _ (transport _ _ _ _ _ _ _) = _
  rw [transport_spoke, project_spoke]
  rfl

def showCut :
    RankHom (Q.S.win w)
      (Sb (D.panel.J (D.s v (R.win (e v) x (0+t) (w+t))))) :=
  (projectAt (d := d) hD t w).comp (Q.decode w)

theorem showCut_win (u : Sb (XP P (e v) x 0 w)) :
    showCut hD Q t w (Q.win w u) = projectAt (d := d) hD t w u := by
  change projectAt (d := d) hD t w (Q.decode w _) = _
  rw [Q.decode_win]

variable {T : GradeSys.{0}} {M : Signals Ω T} (C : Cell P d (e v) x M)
  (K₀ : Mask R (e v) x G) (hp : P.Valid L)

def illuminate :
    View D.panel.left M (C.lens Q K₀ hp) w (D.s v (R.win (e v) x (0+t) (w+t))) where
  showCut := showCut hD Q t w
  scale := by
    have h := (showCut hD Q t w).rk_apply ⊤
    rw [map_top, Sb.rk_top, D.panel.len_J, Q.S.rk_top, Q.mass, mul_one] at h
    exact h.symm
  slice {z _ _} hz := by
    obtain ⟨ι, _, p, y, rfl⟩ := z.exists_page
    change showCut hD Q t w (Q.win w (C.page.map w _)) = _
    rw [showCut_win, C.slice p y _ hz, ← Mor.push_top, projectAt_spoke, map_top,
      Mor.push_top, Panel.slice_point]
    rfl
  gate g u := by
    change showCut hD Q t w (Q.win w (C.page.map w _)) =
      Mor.push _ (showCut hD Q t w (Q.win w _))
    rw [showCut_win, showCut_win, C.gate, projectAt_spoke]
    rfl

theorem spot {c : R.Stationary} (hc : P.Clocks c d) (m : Marker G) {Z : R.L (e v)}
    (f : Mor Z (R.win (e v) x (0+t) (w+t)))
    (hf : (c.clock (e v) x).move t (K₀.spot m w) = f.range) :
    (illuminate hD Q t w C K₀ hp).showCut ((C.lens Q K₀ hp).spot m w) =
      (D.panel.J.map ((D.s v).map f)).range := by
  change showCut hD Q t w (Q.win w (P.winSub (e v) (K₀.spot m w))) = _
  rw [showCut_win]
  change project hD v x _ _ ((d.clock _ _).move _ _) = _
  rw [← hc, hf, project_range hD hp]

include hD

theorem plate
    {c : R.Stationary} (hc : P.Clocks c d) (z : A → ℝ)
    (C : Cell P d (e v) (K.row z) M)
    (K₀ : Mask R (e v) (K.row z) G)
    (Q : Win.UnitScale (d.clock (e v) (P.row (K.row z))) H)
    (hK : ∀ (m : Marker G) (w : PosReal) (t : ℝ),
      (c.clock (e v) _).move t (K₀.spot m w) =
        (((K.loc v).emit 0 m.order m.band z).seg (0+t) (w+t)).range) :
    Nonempty (Plate D.panel.left M (C.lens Q K₀ hp) (D.diagram.loc v) z) := by
  let L := C.lens Q K₀ hp
  let dv := D.diagram.loc v
  have aux (a : ℝ) (w : PosReal) :
      ∃ V : View D.panel.left M L w (dv.slab z a (a+w)), ∀ m : Marker G,
        V.showCut (L.spot m w) =
          (D.panel.J.map ((dv.emit 0 m.order m.band z).seg a (a+w))).range := by
    generalize hb : a + w.val = b
    have hz : w.val + a = b := (add_comm _ _).trans hb
    have ht : ∃ t, a = 0+t ∧ b = w.val+t := ⟨a, (zero_add _).symm, hz.symm⟩
    obtain ⟨t, rfl, rfl⟩ := ht
    exact ⟨illuminate hD Q t w C K₀ hp, fun m => spot hD Q t w C K₀ hp hc m _ (hK m w t)⟩
  choose view hv using aux
  exact ⟨view, hv⟩

variable [Mul G] [Win.RoomAPI]
  {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {B : Bank T Key} {ρ : Gp p → G}
include hp

/-- A chamber on the assembled diagram at a node with funded payload.
We presume the slot masks have the required bound and contain the actual spots
(in raw windows). They needn't be the kit's capacity markers. -/
theorem chamber
    {c : R.Stationary} (hc : P.Clocks c d) (hK : K.Valid W c)
    (z : A → ℝ) (hz : 0 < width z)
    (hh : W.hub v z ≤ 0) (hs : ∀ m : Marker G, W.Short m.band)
    (C : Cell P d (e v) (K.row z) M)
    (K₀ : Mask R (e v) (K.row z) G)
    (hspot : ∀ m w, K₀.spot m w = (((K.loc v).emit 0 m.order m.band z).seg 0 w).range)
    (hf : C.Funded B ρ K₀.shade K₀.spot) :
    Nonempty (Chamber D.panel.left (D.diagram.loc v) z M ρ B) := by
  have hl := S.win_law (e v) (P.row (K.row z))
  rw [hp.gen_len, one_mul, hK.len_row hz.le] at hl
  obtain ⟨Q⟩ := Win.UnitScale.exists_form (d.clock _ _) hl hz
  obtain ⟨p₀⟩ := plate hD hp hc z C K₀ Q (fun m w t => by
    rw [hspot]
    exact hK.move v hz.le hh m.order_pos.le (hs m) ..)
  exact ⟨Q.S, C.lens Q K₀ hp, p₀, C.lens_jensen Q K₀ hp hf⟩

end Projection
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
