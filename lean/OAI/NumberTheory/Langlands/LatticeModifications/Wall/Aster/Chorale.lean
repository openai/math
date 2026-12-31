module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Year.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Customs

/-!
# Aster: WK ledger on step-weighted homology
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open Topology.Langlands
open AG Space Mint Filter Set Setting Plaques

variable {R : Roster} {S : Shape R} {N : Ordnance S} {a b : ℕ}
    [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelLegend R]
    {i : R.I} {j : ℤ} {e : (S.profile i).Aux → ℕ} {x : S.Scroll i a}
    {q t : Year N a}

namespace Year

/-- Refined pure ticket. -/
@[expose] public def Pure (q : Year N a) (i : R.I) (j : ℤ)
    (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) (w : (q.node i Unit).K) :=
  EO.charge w = EO.part j (q.yes.legend i e x)

/-- Ticket: WK representative reading the class after refinement. -/
@[expose] public def Ticket (q : Year N a) (i : R.I) (j : ℤ)
    (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) (w : (q.node i Unit).K) :=
  ∃ (t : Year N a) (h : q ≤ t),
    (step h i Unit).pull (EO.charge w) = EO.part j (t.yes.legend i e x)

variable [ReelLegible R] [EAPI R.k]

omit [ChowCharge R.k] in
public lemma part_step (h : q ≤ t) :
    (step h i Unit).pull (EO.part j (q.yes.legend i e x)) =
      EO.part j (t.yes.legend i e x) := by
  rw [Node.Map.pull_part, step, q.yes.legend_step]


variable {w : (q.node i Unit).K}

public lemma Pure.ticket (p : q.Pure i j e x w) : q.Ticket i j e x w :=
  ⟨_,le_rfl, by rw [p,part_step]⟩

public lemma Ticket.pure_after (p : q.Ticket i j e x w) [Piezo R.k] :
    ∀ᶠ y in atTop, ∃ h : q ≤ y,
      y.Pure i j e x ((step h i Unit).kPull w) := by
  obtain ⟨z,k,g⟩ := p
  filter_upwards [eventually_ge_atTop z] with y h
  refine ⟨k.trans h,?_⟩
  rw [Pure, ← Piezo.pull_charge, ← step_trans k h, Node.Map.pull_trans, g, part_step]

variable (N i j e x)

public lemma pure_high [Piezo R.k] [Subsingleton R.I] [CrownAPI S] [ReelWarm R] :
    ∀ᶠ t : Year N a in atTop, ∃ w, t.Pure i j e x w := by
  obtain ⟨q⟩ : Nonempty (Year N a) := inferInstance
  filter_upwards [q.tunes i Unit] with t h
  obtain ⟨k,s⟩ := h
  obtain ⟨w,l⟩ := s.lift (EO.part j (q.yes.legend i e x))
  exact ⟨_,l.trans (part_step k)⟩

end Year

open Year WT

private def Heard (i : R.I) (j : ℤ) (e : (S.profile i).Aux → ℕ)
    (x : S.Scroll i a) (z : Score N i) :=
  ∀ (q : Year N a) (w), q.Ticket i j e x w → z = q.song i w

open Classical in
private def hum (N : Ordnance S) (i : R.I) (j : ℤ) (e : (S.profile i).Aux → ℕ) (x : S.Scroll i a) : Score N i :=
  epsilon (Heard i j e x)

variable [ReelLegible R] [EAPI R.k] [Piezo R.k] [Subsingleton R.I] [CrownAPI S]
  [ReelWarm R] [R.Valid] [Lit N] [ScanAPI R] [Lamp.GlowAPI R]

private lemma heard : Heard i j e x (hum N i j e x) := by
  obtain ⟨t,v,p⟩ := (pure_high N i j e x).exists
  refine Classical.epsilon_spec ⟨t.song i v,fun q w h => ?_⟩
  obtain ⟨s,⟨k,b⟩,g,a⟩ := (p.ticket.pure_after.and h.pure_after).exists
  rw [t.song_step i v k,q.song_step i w g]
  exact s.song_congr _ _ _ (b.trans a.symm)

variable (N i j e)

private lemma added (x y : S.Scroll i a) :
    hum N i j e (x + y) = hum N i j e x + hum N i j e y := by
  obtain ⟨q,⟨u,h⟩,v,k⟩ := ((pure_high N i j e x).and (pure_high N i j e y)).exists
  have p : q.Pure i j e (x+y) (u+v) := by rw [Year.Pure,map_add,h,k,map_add,map_add]
  rw [heard q _ p.ticket,heard q u h.ticket,heard q v k.ticket,q.song_add]

private lemma hum_zero : hum N i j e (0 : S.Scroll i a) = 0 := by
  simpa using added (a:=a) N i j e 0 0

private lemma translated (x : S.Scroll i a) (g : R.J) (h : g.Allows a b) (z) :
    hum N i j e (x.post (bounded.translate _ h) rfl) (N.D.stepRep g z) =
      hum N i j e x z := by
  obtain ⟨q,u,p⟩ := (pure_high N i j e x).exists
  obtain ⟨n,m⟩ := change_keys g q.val.t
  obtain ⟨r,d⟩ := eventually_atTop.mp (q.yes.exists_letter i (R.wtDiag g) h)
  have s : ∀ᶠ t : Year N b in atTop, r ≤ t.val := Years.eventually_ge r
  obtain ⟨t,h1,h2,-⟩ := (s.and (Years.eventually_large n)).exists
  obtain ⟨f,d⟩ := d _ h1 t.yes
  have v : t.Pure i j e (x.post (bounded.translate _ h) rfl) (f.map.kPull u) := by
    rw [Year.Pure, ← Piezo.pull_charge, p, Node.Map.pull_part,d]
    rfl
  rw [heard t _ v.ticket,heard q _ p.ticket]
  exact q.song_letter i u t _ (m _ h2) f z

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]

private def family : MarkCH.Family N.D.stepRep (S.profile i).word (Ledger N i) where
  app a :=
    { toFun := hum N i j e
      map_add' := added N i j e
      map_zero' := hum_zero N i j e }
  translate h x z := translated N i j e x _ h z
  expand := by
    intro a b h x
    refine LinearMap.ext fun z => ?_
    have p := translated N i j e x 1 (J.allows_one h) z
    rw [bounded.translate_one,map_one] at p
    exact p

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

public def chorale : MarkCH N.D.stepRep (S.profile i).word →ₗ[ℂ] Ledger N i :=
  (family N i j e).lift

variable {N i j e}

public lemma inject {w} (h : q.Ticket i j e x w) (z) :
    chorale N i j e (MarkCH.inject N.D.stepRep x z) = q.song i w z :=
  ((family N i j e).lift_inject x z).trans (DFunLike.congr_fun (heard q w h) z)

/-- WK reading of step-weighted homology. Any year, any ticket,
integrating any menu by linearity. -/
public lemma chorale_bit {w} (h : q.Ticket i j e x w)
    {V} (co : IsCO V) {c} (k : q.Key V c) {s} (le : R.band a ⊆ s) :
    chorale N i j e (MarkCH.inject N.D.stepRep x (N.D.plaques.bit k.2.small)) =
      (R.Haar.real V : ℂ) • ∑ δ ∈ s, q.beat i δ (flood q.lock c) w :=
  (inject h _).trans (q.song_bit i w co k le)

/-- No fee for a blank Legend part, e.g., wrong degree or over-large decoration. -/
public lemma silence (q : Year N a) (zero : EO.part j (q.yes.legend i e x) = 0) (z) :
    chorale N i j e (MarkCH.inject N.D.stepRep x z) = 0 := by
  have p : q.Pure i j e x 0 := (map_zero _).trans zero.symm
  have h : q.song i 0 = 0 := by simpa using q.song_add i 0 0
  rw [inject p.ticket,h]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
