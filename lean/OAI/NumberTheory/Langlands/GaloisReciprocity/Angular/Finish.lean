module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Jig
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Appending final static operands; sensor budgets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable {A Y : Alphabet} {R : ℝ}

lemma Tri.close (h : Setup F C f) (x : Tri f s b S A)
    (a : S.Flag A) (q₀ : f.Pane s b → S.Flag A) (e : ℝ)
    (ha : ∀ j, dist (x.fire j) a ≤ e)
    (hq : ∀ i, dist (x.q i) (q₀ i) ≤ e) :
    dist (x.pad h 0) ((f.pix s b).paint F (fun i => a + q₀ i + x.t)) ≤ 2*e := by
  let px := f.pix s b
  have he : dist ((F.reduce (f.X s b)).flag (h.echo x.fire))
      ((F.slot _).play a) ≤ e := by
    have := ((h.slot.reduction (f.X s b)).dist_le ..).trans (h.dist_echo ha)
    simpa only [Setup.echo_const, Beam.flag_play] using this
  rw [pad, spin_zero]
  rw [px.paint_add h.slot, px.paint_add h.slot, px.paint_const h.slot, px.paint_const h.slot]
  apply (dist_sum_le ..).trans
  rw [dist_self, add_zero, two_mul]
  exact (dist_sum_le ..).trans (add_le_add he (px.dist_paint_le h.slot hq))

variable {X : Shape K}

lemma finish_close (h : F.SlotLaw) (px : Pixel X)
    {x : (F.slot X).Flag A} {q : px.pane → S.Flag A} {e}
    (hd : dist x (px.paint F q) ≤ e) (a : S.Flag A) :
    dist (x + (F.slot X).play a) (px.paint F (fun i => q i + a)) ≤ e := by
  rw [px.paint_add h, px.paint_const h]
  apply (dist_sum_le ..).trans
  simpa

/-- Extend by a static adjunct and turn. -/
def pivot (px : Pixel X) (d : S.Flag Y) (g : px.pane → Equiv.Perm (A.prod Y))
    (x : (F.slot X).Flag A) :=
  px.rotate g ((F.slot X).adjoin x d)

lemma pivot_add (h : F.SlotLaw) (px : Pixel X) (d : S.Flag Y)
    (g : px.pane → Equiv.Perm (A.prod Y))
    (x : (F.slot X).Flag A) (a : S.Flag A)
    (hs : ∀ i, rename (g i) (S.run (.left _ _) a) = S.run (.left _ _) a) :
    pivot px d g (x + (F.slot X).play a) =
      pivot px d g x + (F.slot X).play (S.run (.left _ _) a) := by
  rw [pivot, Screen.adjoin_add_left, ← Screen.play_run, px.rotate_add h]
  unfold pivot
  congr 1
  rw [← px.paint_const h, px.rotate_paint h, funext hs]

lemma pivot_close (h : F.SlotLaw) (px : Pixel X) {d : S.Flag Y}
    (g : px.pane → Equiv.Perm (A.prod Y))
    {x : (F.slot X).Flag A} {a : S.Flag A}
    {e ε} (hx : dist x ((F.slot X).play a) ≤ e) (hd : dist d 0 ≤ ε) :
    dist (pivot px d g x)
      (px.paint F (fun i => rename (g i) (S.run (.left _ _) a))) ≤ e+ε := by
  rw [pivot, ← px.rotate_paint h g (fun _ => S.run (.left _ _) a),
    px.dist_rotate h, px.paint_const h, Screen.play_run, ← Screen.adjoin_zero]
  apply (dist_triangle _ ((F.slot X).adjoin ((F.slot X).play a) d) _).trans
  rw [Screen.dist_adjoin_left, Screen.dist_adjoin_right]
  exact add_le_add hx ((mul_le_of_le_one_left dist_nonneg (Rack.rank_le_one _)).trans hd)

lemma Ticket.pivot_add (v : Venue F C f b) (hr : Radius c R)
    {d : S.Flag Y} {g} {x : (F.slot (f.X s b)).Flag A}
    {n} (h : Ticket s R n (pivot (f.pix s b) d g x))
    {a : S.Flag A} {D} (ha : Tail a D) (hD : D ≤ c.M^500)
    (hs : ∀ i, rename (g i) (S.run (.left _ _) a) = S.run (.left _ _) a) :
    Ticket s R (n+1) (pivot (f.pix s b) d g (x + (F.slot _).play a)) := by
  rw [Angular.pivot_add v.slot _ _ _ _ _ hs]
  exact h.add (Ticket.play v hr ((Tail.run_iff _).mpr ha) hD)

lemma Ticket.reads (v : Venue F C f b) (hr : Radius c R) {p : c.Plan}
    {x : (F.slot (f.X s b)).Flag A} {n} (h : Ticket s R n x) (hn : n ≤ 10)
    {a : f.Pane s b → S.Flag A}
    (hd : dist x ((f.pix s b).paint F a) ≤ c.M^5000 * p.error)
    {t} {spool B D : Alphabet} {l : f.Pane s b → Port B D}
    (u : Port A (D.prod spool))
    (he : ∀ i, S.run u (a i) = S.run (.left _ _) (C.tag (l i) t)) :
    f.Reads F C s b p R t spool l := by
  apply (h.run u).target v hr hn (p.error_pos v.big.T_one).le
  rw [← Pixel.paint_run _ v.slot, ← funext he, Pixel.paint_run _ v.slot, Rack.dist_run, dist_comm]
  exact hd

variable {m d : ℕ} {M : Mission} {L : Stage M} {T : ℝ}

abbrev tempo (M : Mission) (d m : ℕ) (T : ℝ) : Tempo := ⟨d,M.r,m,T⟩

lemma Venue.budget (v : Venue L.F L.C (Frame.tiles L d m T) b)
    {x : (L.slot s b).Flag A}
    (ht : ∀ R, Radius (tempo M d m T) R → (Frame.tiles L d m T).Target L.F s b 0 R x) :
    L.Budget (tempo M d m T).k T s b x := by
  intro r hr
  obtain ⟨y,hy,ty,dy⟩ := v.stub hr le_rfl (ht r hr)
  exact ⟨y,hy,ty,by simpa [div_eq_mul_inv] using! dy⟩

lemma Setup.echo_beacon (h : Setup L.F L.C (Frame.tiles L d m T))
    {x : (Frame.tiles L d m T).Fire s L.S A}
    (hx : ∀ i, Tail (x i) ((tempo M d m T).M^100)) :
    L.Beacon (tempo M d m T).k T (h.echo x) where
  budget t _ hb := (h.venue hb).budget fun _ hr => (h.venue hb).target_echo t hx hr
  matchesLens t _ _ hb hc _ hd r hr := by
    have hm := (h.venue hb).match_echo hx hr t hc _ hd
    dsimp only [lookL, lookR] at hm
    simpa only [Beam.flag_comp] using! hm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
