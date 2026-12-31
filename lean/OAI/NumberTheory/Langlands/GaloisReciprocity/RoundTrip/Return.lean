module

public import OAI.NumberTheory.Langlands.LayerScore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Duet

/-!
# Return leg: from strips on a hot film to saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t} {D E : Desk t}

open League

/-- Full roster plus one horizontal per high query and level. -/
abbrev Encore (D : Desk t) := D.roster.duet (Note D)

def line (x : D.F.Single) (a : Note D) : Readout (Encore D) t :=
  .gen (.inf (.var (.inl x)) (.var (.inr (.one a))))

def strip (g : Film v (Encore D) t) (B : t.Frame L) : Strip D :=
  fun x a => g.profile (line x a) B 1

def Resonant (d : t.Frame L → Strip D) : Prop :=
  ∃ u : Ultrafilter ℤ, (u : Filter ℤ) ≤ atTop ∧
    ∀ B, Echo (d B) u (-B.val.band.hi) (-B.val.band.lo)

/-- Cleared layer construction on a venue. -/
def Refrain (s : League f t) : Prop :=
  ∀ p : s.Stop, ∃ v, ∃ g : Film v (Encore p.D) t,
    s.Member v ∧ g.Hot ∧ p.b.full.Record ⊆ (g.pull Roster.inl).Record ∧
    Resonant (strip g)

/-- Additional consequence of the focus analysis. Strong-strong overlaps
are already still. -/
def TwinLights (f : Fixture L) (t : Terrain) : Prop :=
  ∀ {v w : Venue f} {D : Desk t} (g : Film v (Encore D) t)
    (h : Film w (Encore D) t),
    g.Hot → h.Hot → Focus g.profile h.profile →
    (∀ e, Floats (h.profile e)) ∧
    ∀ x : D.S.Single, ∀ a, Still (h.profile (line (D.sf x) a))

lemma strip_at (g : Film v (Encore D) t) (x a B d) :
    g.profile (line x a) B d = strip g B x a := rfl

lemma Resonant.focus {g : Film v (Encore D) t} {h : Film w (Encore D) t}
    (r : Resonant (strip g)) (fo : Focus g.profile h.profile) :
    Resonant (strip h) := by
  obtain ⟨u,hu,echo⟩ := r
  obtain ⟨l,n,_,lim⟩ := fo
  refine ⟨u,hu,fun B => ?_⟩
  let c (k : Shrinker) := B.shrink k k.2
  have eq : (Ultrafilter.of l).bind (fun _ => u) = u := by
    ext z
    change (∀ᶠ _ in ((Ultrafilter.of l) : Filter Shrinker), z ∈ u) ↔ z ∈ u
    simp
  rw [← eq]
  refine ultra (a := -B.val.band.hi) (b := -B.val.band.lo) (s := fun k => strip g (c k)) (l := fun _ => u) (fun k => echo (c k)) (Ultrafilter.of l) ?_
  intro x a
  have h := lim (line x a) B 1 zero_lt_one
  simp_rw [strip_at] at h
  exact h.mono_left (Ultrafilter.of_le _)

lemma cast_strip (c : Cast s v (Encore D)) (B : t.Frame L) (x) (a) :
    strip c.film B x a =
      rk (c.d.v (.inl x) ⊓ c.K.hf (c.d.h (Roster.extra a))) := by
  unfold strip line
  rw [Film.profile,c.b.rank,c.b.mass,one_mul,mul_div_cancel_right₀ _ B.val.mass_pos.ne',
    ← c.d.hv]
  rfl

lemma score_horizontal (q : D.Pair) {I : Type} [Fintype I] (x : I → D.F.Single)
    (w : I → ℝ) (r : ℝ) (z : D.H.Single) :
    q.score x w r (D.hf z) = D.bid x w r z := by
  simp only [Desk.Pair.score, Desk.bid, ← q.horizontal, ← q.low.app_inf,
    q.low.rk_app, D.hf.rk_app]

lemma score_cast (hL : t.L ≤ L) {p : Stop s} {c : Cast s v (Encore p.D)}
    (next : p.next c.stop (c.d.pull Roster.inl))
    {I : Type} [Fintype I] {x : I → p.D.F.Single} {w : I → ℝ} {r : ℝ} {z : p.D.H.Single}
    (hw : ∀ i, 0 ≤ w i) (hz : p.Wins x w r z)
    {g : Strip p.D} {q} (hq : Bears g q) (B : t.Frame L)
    (ex : ∀ i a, g (x i) a = strip c.film B (x i) a)
    (et : ∀ a, g ⊤ a = strip c.film B ⊤ a)
    (y) : q.score x w r y ≤ q.score x w r (p.D.hf z) := by
  obtain ⟨j,jd⟩ := next.decode hL
  have top : c.d.v (.inl (⊤ : p.D.F.Single)) = ⊤ :=
    (jd.v ⊤).symm.trans j.f.app_top
  rw [score_horizontal]
  refine score_bound hw hq (fun a => ?_) y
  simp_rw [ex,et,cast_strip,top,top_inf_eq,c.K.hf.rk_app]
  exact hz _ _ next (c.d.h (Roster.extra a))

open Terrain.Frame

lemma fade_strip {g : Film v (Encore D) t} {z : Film w (Encore D) t}
    (r : Relights g.profile z.profile) (h : ∀ e, Floats (g.profile e)) :
    ∃ m : Luster, ∀ (B : t.Frame L) x a,
      m.has (fun d => strip g (slide B d) x a) (strip z B x a) := by
  obtain ⟨q,m,⟨l,n,_,lim⟩,_,avg⟩ := r
  have eq (e) (B) : q e B 1 = g.profile e B 1 := by
    refine tendsto_nhds_unique (lim e B 1 zero_lt_one)
      (tendsto_const_nhds.congr (fun k => ?_))
    exact (h e).band rfl zero_lt_one (mul_pos k.property zero_lt_one)
  refine ⟨m,fun B x a => ?_⟩
  have val := avg (line x a) B 1 zero_lt_one
  simp_rw [eq,strip_at] at val
  exact val

lemma frame (t : Terrain) (le : t.L ≤ L) {a b : ℝ} (lt : a < b) (w : b-a ≤ t.L) :
    ∃ B : t.Frame L, -B.val.band.hi = a ∧ -B.val.band.lo = b := by
  refine ⟨⟨⟨⟨-b,-a,by linarith,by linarith⟩,1,zero_lt_one⟩,?_⟩,neg_neg _,neg_neg _⟩
  change -a - -b < _
  linarith [t.L_pos]

theorem saturated (onAir : s.OnAir) (twin : TwinLights f t) (ref : Refrain s)
    {p : s.Stop} (hp : p.Greedy) : p.D.Saturated := by
  obtain ⟨v,g,vm,gh,gn,gr⟩ := ref p
  obtain ⟨w,r,foc⟩ := s.studio.focus v
  obtain ⟨h,hh,hn,hf⟩ := foc g gh
  obtain ⟨_,_,cast⟩ := onAir.air (r.member vm)
  obtain ⟨c,cn,hc⟩ := cast h hh
  have next : p.next c.stop (c.d.pull Roster.inl) :=
    Set.Subset.trans gn (Film.pull_record_sub (hn.trans cn) Roster.inl)
  obtain ⟨float,still⟩ := twin g h gh hh hf
  obtain ⟨m,avg⟩ := fade_strip hc float
  obtain ⟨u,hu,echo⟩ := gr.focus hf
  constructor
  · obtain ⟨B,-⟩ := frame t onAir.le t.L_pos (sub_zero _).le
    choose q qh _ using fun d => echo (slide B d)
    obtain ⟨q',qh',-⟩ := resonate qh m.toMix m.one (avg B)
    refine ⟨q',?_⟩
    intro I _ x w hw r
    obtain ⟨z,hz⟩ := hp I x w hw r
    exact ⟨z, score_cast onAir.le next hw hz qh' B (fun _ _ => rfl) (fun _ => rfl)⟩
  · refine ⟨u,hu,fun a b lt le => ?_⟩
    obtain ⟨B,rfl,rfl⟩ := frame t onAir.le lt le
    obtain ⟨q,qh,qu⟩ := echo B
    refine ⟨q,?_,qu⟩
    have hit x a : strip h B (p.D.sf x) a = strip c.film B (p.D.sf x) a := by
      refine (m.constant _).eq' (avg B _ _) (fun d => ?_)
      rw [← strip_at _ _ _ _ 1, ← strip_at _ _ _ _ 1]
      exact still x a _ _ _ _ zero_lt_one zero_lt_one
    intro x r
    have pos (_ : Unit) : (0:ℝ) ≤ 1 := zero_le_one
    obtain ⟨z,hz⟩ := hp Unit (fun _ => p.D.sf x) (fun _ => 1) pos r
    refine ⟨z,fun y => ?_⟩
    have bound := score_cast onAir.le next pos hz qh B (fun _ => hit x)
      (fun a => by simpa using hit ⊤ a) y
    simpa [Desk.Pair.score] using bound

theorem saturation (onAir : s.OnAir) (twin : TwinLights f t) (ref : Refrain s)
    (greedy : s.HasGreedy) (K : s.campus.Kiosk) :
    ∃ (E : s.campus.Kiosk) (u : K.Push E), E.Saturated ∧ Campus.Saves K E u := by
  obtain ⟨p,j,sv,hp⟩ := greedy K
  exact ⟨p.K,j,saturated onAir twin ref hp,sv⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
