module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.Viewport.Mosaic.RayScene
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley.WideShot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp.LensFilm
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Fit

/-!
# Forum on the first lens

We use the ray mosaic in the first lens visor. The first lens maps
exactly and losslessly to this mosaic; all other lenses map via
restriction to the first visor, with a rank bound. The two input beams
are interlaced with these maps as they factor via slot beams specialized
to this common visor.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections Seat Arith

variable {R : Arith} {g : Geo} {k : Seat R g.K} {M : MountOp g.S R} {D : LowDeck k M g.F}
variable {w t : ℝ} [SpCylAPI] (hs : g.F.SlotLaw) (hd : D.Good) (he : D.Exposed)

namespace Interlace

variable {p : Nat.Primes} {d : Shot} {X Y : Shape g.K}
variable (T : k.SetUp M w p (-t) 0)
variable (h : d.Setting k .low X Y w t) (e : p = d.p)

include hs hd he h e

local notation "W" => T.lensVisor X.thick Y.thick

omit [SpCylAPI] in
theorem viewport (H : k.Hall p w X.thick) :
    T.Viewport X.thick W ∧ T.size W = d.area X Y := by
  subst p
  obtain ⟨r⟩ := T.reel h hs hd he
  refine ⟨⟨H, fun A => ?_⟩, r.size⟩
  have z := r.zoneL (A := A) ⊤
  rwa [r.play.cut_top, T.glass_top] at z

variable {c : Pitch.Arc} [Fintype (Rays g p c)]
variable {σ : k.Shutters p X.thick (fun τ : Rays g p c => curtain g k p c τ)}

theorem primary {P : T.Viewport X.thick W} (m : P.Mosaic σ) :
    ∃ f : Beam (g.F.lens d X Y).screen m.screen, f.Exact ∧
      (∀ {A} (x : (g.F.lens d X Y).screen.Cut A), rk (f.cut x) = rk x) ∧
      f.comp (g.F.left d X Y) = m.view hs hd X h.broad_left inf_le_left := by
  subst p
  obtain ⟨r⟩ := T.reel h hs hd he
  refine ⟨m.splice.comp r.play, m.exact_splice r.exact_play r.zoneL,
    fun x => (m.rk_splice (r.zoneL x)).trans (r.rk_play x), Beam.ext fun x => ?_⟩
  rw [Beam.cut_comp, Beam.cut_comp, r.left]
  rfl

theorem secondary {V : Visor T.win} {P : T.Viewport X.thick V}
    (m : P.Mosaic σ) (le : V ≤ W) :
    ∃ f : Beam (g.F.lens d X Y).screen m.screen,
      (∀ A, RankBound (@f.cut A) (d.area X Y / T.size V)) ∧
      f.comp (g.F.left d X Y) = m.view hs hd X h.broad_left (le.trans inf_le_left) ∧
      f.comp (g.F.right d X Y) = m.view hs hd Y h.broad_right (le.trans inf_le_right) := by
  subst p
  obtain ⟨r⟩ := T.reel h hs hd he
  refine ⟨m.splice.comp ((Visor.res le).comp r.play),
    ?_, Beam.ext fun x => ?_, Beam.ext fun y => ?_⟩
  · intro A x y hxy
    have z (x : (g.F.lens d X Y).screen.Cut A) :
        k.Zoned (M.r.tile A) w d.p (-t) 0 X.thick
          (T.glass V ((Visor.res le).cut (r.play.cut x))) := by
      rw [T.glass_res]
      exact P.inf (P.frame A) (r.zoneL x)
    simp only [Beam.cut_comp, m.rk_splice (z _)]
    rw [div_mul_eq_mul_div, le_div_iff₀' m.size, ← r.size,
      ← r.rk_play y, ← r.rk_play x]
    exact T.res_diff le (r.play.monotone hxy)
  · erw [Beam.cut_comp, Beam.cut_comp, Beam.cut_comp, r.left, T.res_input]
    rfl
  · erw [Beam.cut_comp, Beam.cut_comp, Beam.cut_comp, r.right, T.res_input]
    rfl

end Interlace

namespace Volley.Positioned

variable {v : Volley} (h : v.Positioned k w t) (T : k.SetUp M w v.p (-t) 0)

include h hs hd he T

theorem forum [EvalRank]
    (H : Showing g k M v.p w v.center.band (v.start g.K).thick) : v.Nests g := by
  let := H.rays
  obtain ⟨P, eq⟩ := Interlace.viewport hs hd he T h.first rfl H.toHall
  rw [h.toConcentric.area g.K le_rfl h.one] at eq
  obtain ⟨m⟩ := P.mosaic H.shutters (eq.symm ▸ v.area_pos 1)
  let u := m.view hs hd _ H.wide inf_le_left
  obtain ⟨f, exact_f, rk_f, left⟩ := Interlace.primary hs hd he T h.first rfl m
  refine ⟨{ p := v.p
            target := v.target
            Pane := Rays g v.p v.center.band
            addr := fun j τ => τ.val (v.pitch j)
            scene := m.scene
            beam := u.comp (g.F.reduce (v.start g.K)) },
    rfl, rfl, ?_, m.sound, m.rank, f, exact_f, rk_f, ?_⟩
  · intro τ
    obtain ⟨z, k', hz, tag⟩ := τ.property
    refine ⟨z, k', hz, ?_, fun j hj hu => ⟨?_, tag _⟩⟩
    · simpa [pitch] using tag (v.pitch 0)
    · change (step g.K v.p k' z (v.pitch j)).1.toAdd ∈ (v.target j).band.region
      rw [h.align hj hu]
      exact (step_mem ..).mpr hz
  dsimp only
  rw [left]
  refine ⟨rfl, m.local_view hs hd _ _ _ (by rw [sup_idem]; exact H.broad) _
    (fun z n => by simpa [pitch] using Watches.box_support v.center n), ?_⟩
  intro j hj hu
  have hj' : 1 ≤ j := by omega
  have s := h.shot hj' hu
  obtain ⟨e, bd, l, r⟩ := Interlace.secondary hs hd he T s rfl m
    (T.via_frame fun A => by
      rw [T.frame_lens, T.frame_lens]
      exact h.nest H.toLaws hj hu _)
  rw [h.toConcentric.area g.K hj' hu, eq] at bd
  refine ⟨e,l,bd,?_⟩
  rw [r]
  refine m.local_view hs hd _ _ _ (fitsPair s.broad.le) _ (fun z n => ?_)
  have align : (v.target j).band = pitched v.p v.center.band (v.pitch j) :=
    h.align hj' hu
  rw [← align]
  exact Watches.box_support (v.target j) n

end Volley.Positioned
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
