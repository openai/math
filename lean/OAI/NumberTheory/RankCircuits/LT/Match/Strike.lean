module
public import OAI.NumberTheory.RankCircuits.LT.Match.Setup
public import OAI.NumberTheory.RankCircuits.LT.Match.Shot
public import OAI.NumberTheory.RankCircuits.LT.Geo.Law
public import OAI.NumberTheory.RankCircuits.LT.Finite.Law
import OAI.NumberTheory.RankCircuits.LT.Amp.Restrict
import OAI.NumberTheory.RankCircuits.LT.Base.Product

/-! Compare traces with escape and matched middle factors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

private lemma grab {A : Parcel K} {p : GL2 (Ade K) → Prop}
    (c : IsClosed {g | p g}) (h : A.Within {g | p g}) : Held A p := by
  obtain ⟨s,hp,hc,hs⟩ := h.compact c
  exact ⟨_,hc,hs,fun _ hg => hp hg⟩

namespace Side

variable (P : Side m K)

/-- Test in middle presentation. -/
def strike (n : ℕ) (M : Parcel K) (N : ℕ) : Parcel K :=
  P.spike n * M * bell (P.C ^ N)

def Traces (A : Parcel K) (z : ℂ) : Prop :=
  Ade.rightLevel K A ∧ ∃ f, A.Has f ∧ Kernel.tr P.s P.spin f = z

private lemma control {v : Place K} {w : Place E}
    {f : GL2 (Ade K) → GL2 (Ade E)}
    (hp : Prism v w f) {M : Parcel K}
    (h : M.Local {v}ᶜ)
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (hs : ∀ n, 0 < n →
      (P.spike n).Within {g | Spiky v w (traceDet ∘ f) (r n) g}) (N : ℕ) :
    ∀ᶠ n in atTop, Held (P.strike n M N) (Dark (traceDet ∘ f)) := by
  obtain ⟨B,hB⟩ := hp.escape (fun _ => Ade.finite_diag)
    (grab (Rooted.closed _) h.within)
  filter_upwards [eventually_gt_atTop 0, hr.eventually (eventually_gt_atTop B)] with n hn hl
  exact hB _ hl _
    (grab (spiky_closed _ _ _ (by have := hp.continuous; fun_prop) _) (hs _ hn)) _

end Side

private lemma shades {cast : GL2 (Ade K) → Ade E × Ade E} {A : Parcel K}
    (h : Held A (Dark cast)) {f} (hf : A.Has f) :
    ∀ x, f x ≠ 0 → Geo.Escapes (cast x) := by
  obtain ⟨s,hs,ha,e⟩ := h
  exact fun x hx y _ => e x ((hf.within_iff hs.isClosed).mp ha hx) y

namespace Setup
variable {t : Flight K E} (p : Setup t S) [FiniteLaw]

private lemma fixed_pair : t.FinitePair (p.esc.v.under t.i) p.esc.v :=
  FiniteLaw.pair t (p.good p.esc.mem) rfl p.dark

omit [FiniteLaw] in
private lemma down_spike (n) :
    p.down.spike n = (p.esc.v.under t.i).CI t.d n := by
  rw [Side.spike, p.inert_k p.score.dark]
  rfl

variable {X : Parcel E} {Y : Parcel K}

lemma strike_match
    (hx : X.Local p.up.e.away) (hy : Y.Local p.down.e.away)
    (hm : t.Matches X Y) (N) (n) (hn : 0 < n) :
    t.Matches (p.up.strike n X N) (p.down.strike n Y N) := by
  have e : p.down.C ^ N = carry t (p.up.C ^ N) := (map_pow (carry t) p.up.C N).symm
  have h : t.Matches (p.up.spike n) (p.down.spike n) := by
    rw [p.down_spike]
    exact p.fixed_pair.CI n hn
  rw [Side.strike, Side.strike, e]
  refine ring_both _ (h.mul hm ?_ (p.down.spike_local n) ?_ hy p.down.e.disjoint_away) _
  · rw [p.above_esc]; exact p.up.spike_local n
  · rw [Key.away, Set.preimage_compl, p.above_esc]
    exact hx

lemma strike_compare [Geo.Law]
    (hx : X.Local p.up.e.away) (hy : Y.Local p.down.e.away)
    (hm : t.Matches X Y) (N) :
    ∀ᶠ n in atTop, ∀ x y : ℂ, p.up.Traces (p.up.strike n X N) x →
      p.down.Traces (p.down.strike n Y N) y → y = t.d * x := by
  let r := fun n : ℕ => (p.esc.p.val : ℝ)^n
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast p.esc.p.prop.one_lt)
  have u := p.up.control (prism_up t (w:=p.esc.v) rfl p.dark) hx r hr
    p.fixed_pair.escapeUp N
  have d := p.down.control (prism_down t (w:=p.esc.v) rfl p.dark) hy r hr
    (fun n hn => by rw [p.down_spike]; exact p.fixed_pair.escapeDown n hn) N
  filter_upwards [u, d, eventually_gt_atTop 0] with n hu hd hn
  rintro _ _ ⟨lx,f,hf,rfl⟩ ⟨ly,g,hg,rfl⟩
  rw [p.down_spin]
  exact Geo.Law.comparison (s:=1) one_pos (p.strike_match hx hy hm N n hn) hf hg lx ly
    (shades hu hf) (shades hd hg)

end Setup

end OAI.NumberTheory.RankCircuits.LT.Match
