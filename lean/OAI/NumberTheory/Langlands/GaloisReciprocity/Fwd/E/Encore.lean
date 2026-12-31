module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Reprise
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Fits
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph.Line
import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Sensor

/-! Simultaneous selection of panels and construction of the concert. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open Delivery ArithmeticIntersections
open scoped Ac

variable {f : Farm P U} {y : f.State} {k : f.Sky} {j : I → ℕ}
    {c : Farm.Company y k j} {bins : I → Bins} {d : f.Light} {n : ℕ}

lemma Enough.two (h : Enough P.toPacket n) : 2 ≤ n :=
  le_trans (by decide) h.2

/-! Simultaneous wins. Required only when the grading anchor
is eventually bounded and near nominal. -/

def Cast.Visiting {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {v : Visit y}
    (a : Cast v n M) (d : f.Light) (b : I → Bins) :=
  Located U (v.base d) v.anchor → a.Wins (v.base d) b

structure Lucky (c : Farm.Company y k j) (d : f.Light) (b : I → Bins) : Prop where
  dry (n : ℕ) (hn : P.d < n) (B) : (c.dry hn B).Visiting d b
  wet (n : ℕ) (hn : P.d < n) (w hp B l) : (c.rain hn w hp B l).Visiting d b

private lemma many_imp {p : Prop} {q : p → (I → Bins) → Prop}
    (h : ∀ hp, ∀ᶠ b in Bins.many U, q hp b) : ∀ᶠ b in Bins.many U, ∀ hp, q hp b := by
  by_cases hp : p
  · exact (h hp).mono fun _ hb _ => hb
  · exact Eventually.of_forall fun _ h => absurd h hp

lemma Plays.lucky (h : Plays y) (c : Farm.Company y k j) (d : f.Light) :
    ∀ᶠ b in Bins.many U, Lucky c d b := by
  have dry : ∀ᶠ b in Bins.many U, ∀ (n : ℕ) (hn : P.d < n) (B), (c.dry hn B).Visiting d b := by
    refine Bins.many_forall Fits.count fun n => many_imp fun hn =>
      Bins.many_forall Fits.box fun B => many_imp fun hl => ?_
    exact h.charts _ _ _ hl
  have wet : ∀ᶠ b in Bins.many U, ∀ (n : ℕ) (hn : P.d < n) w hp B l,
      (c.rain hn w hp B l).Visiting d b := by
    refine Bins.many_forall Fits.count fun n => many_imp fun hn =>
      Bins.many_forall Fits.window fun w => many_imp fun hp =>
      Bins.many_forall Fits.box fun B =>
      Bins.many_forall Fits.count fun l => many_imp fun hl => ?_
    exact h.charts _ _ _ hl
  filter_upwards [dry, wet] with b a e using ⟨a,e⟩

/-! Panels and cues -/

variable {R : Arith} [R.Full] {π : PrimePlaces R} {L : ℝ} {t : ETape π L}
    {z : Booth y t} {wide : L ≤ bandwidth}

namespace Plays

variable (h : Plays y)

section

variable {v : Visit y} {S : Type} [CompleteLattice S] [Ranked S]
    {g : GradeAccess v.Air S}

lemma rank (hg : g.Tuned U (v.base d) bins) : rk (⊤ : S) = 1 := by
  rw [← hg.write_rk hg.write_top, ← hg.gut_top]
  exact tendsto_nhds_unique (hg.tendsto_rk ⊤)
    (tendsto_const_nhds.congr' (hg.mass.mono fun i hi => by simpa using hi.symm))

variable [CutOK S]
include h

lemma displays {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {a : Cast v n M} (hn : 2 ≤ n) {e : a.engine.Panel S} (he : a.engine.Plays a.tell g e)
    {s : v.Addr} {r} (hf : a.Focus s r) {ev : Icon t → Score2 S}
    (read : ∀ q : Cue y, q.Valid → ev (z.icon q) = g.play (q.sound v s)) :
    z.keys.Plays e ev r where
  pad b k x hx := by
    change ev (z.icon _) = _
    rw [read _ (h.pad hn _ _ _ hx), he _ _ _ hx]
    cases k
    · exact h.pad_focus _ _ hf hn _ false _ hx
    · exact h.pad_focus _ _ hf hn _ true _ hx
  knob b k i u hu := by
    change ev (z.icon _) = _
    have hx : u • unit i ≠ 0 := smul_ne_zero hu (axis_ne_zero _)
    rw [read _ (h.knob ..), he _ _ _ hx]
    cases k
    · exact h.knob_focus _ _ hf _ false _ _ hu
    · exact h.knob_focus _ _ hf _ true _ _ hu

omit [CutOK S] in
/-- A singleton panel needs readiness only on valid cues. -/
lemma dry_castable {a : Cast v n ℂ} (hn : 2 ≤ n) {s : v.Addr} (hf : a.Focus s 1)
    (ready : ∀ q : Cue y, q.Valid → g.Ready (g.vel (q.sound v s))) :
    a.engine.Castable a.tell g := by
  intro b r x hx
  by_cases hr : r = 0
  · subst r
    exact ⟨_, h.pad_focus _ _ hf hn b false x hx, ready _ (h.pad hn _ _ _ hx)⟩
  · have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr
    rw [Engine.line, ← Response.Graph.line_smul _ _ _ hx hr', smul_eq_mul, inv_mul_cancel₀ hr]
    exact ⟨_, h.pad_focus _ _ hf hn b true _ (smul_ne_zero hr' hx),
      ready _ (h.pad hn _ _ _ (smul_ne_zero hr' hx))⟩

end

variable (hc : c.Valid) (hd : CloseLight y d) (hl : Lucky c d bins) (hz : z.Valid k j d bins wide)
    (hn : Enough P.toPacket n)

include h hc hd hl hz hn

lemma dry {m} {B : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L} (fit : B.mass < m) :
    ∃ (e : Engine n ℂ) (p : e.Panel (Cell t m B)),
      e.Wake 1 ∧ z.keys.Plays p (fun x => x.dry m B) 1 := by
  obtain ⟨g,hg,read⟩ := hz.dry m B fit
  have win := hl.dry n hn.1 _ (hd.located (hc.gen_good _) hg) g (rank hg) hg
  have focus := hc.focus_dry hn.1 (B.relax wide)
  obtain ⟨p,hp⟩ := win (h.dry_castable hn.two focus (fun q hq => (read q hq).2))
  exact ⟨_, p, hc.wake .., h.displays hn.two hp focus (fun q hq => (read q hq).1)⟩

lemma panel {m} {B : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L} (fit : B.mass < m) (w : Window) (hp : w.p ∈ P.sig.good)
    (l : ℤ) :
    ∃ p : (c.rain hn.1 w hp (B.relax wide) l).engine.Panel (Bay t m B w.p w.a w.b),
      ∀ r, z.keys.Plays p (fun x => x.wet m B w.p w.a w.b (r-l)) (P.v w.p r) := by
  obtain ⟨g,hg,ready,read⟩ := hz.wet m B fit w hp
  have win := hl.wet n hn.1 w hp _ l (hd.located (hc.wet_good w hp _) hg) g (rank hg) hg
  obtain ⟨p,hp'⟩ := win fun b r x hx =>
    (h.single _ _ b r x hx).imp fun _ hd' => ⟨hd', ready _⟩
  exact ⟨p, fun r => h.displays hn.two hp' (hc.focus _ _ _ _ _ r) (fun q hq => read q hq _)⟩

/-! To compare after shifting, play with this pitch as viewing pitch,
in arbitrarily thin panels. -/

lemma thin (small : L ≤ finalBandwidth) (B : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L)
    (w : Window) (hp : w.p ∈ P.sig.good) (l : ℤ) :
    z.keys.Thin (c.rain hn.1 w hp (B.relax wide) 0).engine (P.v w.p l) w.p w.a w.b := by
  let A (n : ℕ) : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L :=
    ⟨B.band.shift (l * logPrime w.p), B.age / octave n, div_pos B.pos (octave_pos _)⟩
  let m n := 2 * (A n).mass
  have fit : ∀ n, (A n).mass < m n := fun n => by
    unfold m; linarith [(A n).mass_pos]
  refine ⟨m, A, fit, fun _ => rfl, ?_, fun i => ?_⟩
  · have grow : Tendsto octave atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))
    simpa only [m, A, Box.mass, zero_mul, mul_zero] using
      ((tendsto_const_nhds (x := B.age)).div_atTop grow).mul_const
        (B.band.shift (l * logPrime w.p)).len |>.const_mul 2
  obtain ⟨p,hp'⟩ := h.panel hc hd hl hz hn (fit i) w hp l
  refine ⟨_, p, hc.shift _ _ _ _ _ _ (B.band.len_le.trans small) rfl ⟨i,?_⟩,
    by simpa only [sub_self] using hp' l⟩
  exact (mul_div_cancel₀ _ (octave_pos _).ne').symm

end Plays

public theorem reprise : Reprise where
  many := by
    intro P I U f y h k j c hc d hd
    filter_upwards [h.lucky c d] with b hl
    intro R i π L t small wide z hz
    refine
      { ferry := hz.ferry
        pad := fun hn r k _ hx => hz.icon _ (h.pad hn.two _ _ _ hx)
        knob := fun _ _ _ _ _ => hz.icon _ (h.knob ..)
        dry := fun hn _ _ fit => h.dry hc hd hl hz hn fit
        wet := ?_ }
    intro n hn m B p a e fit hp he
    obtain ⟨panel, plays⟩ := h.panel hc hd hl hz hn fit ⟨p,a,e,he⟩ hp 0
    exact ⟨_, panel, fun r => by simpa only [sub_zero] using plays r,
      h.thin hc hd hl hz hn small B _ hp⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
