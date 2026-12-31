module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Policy

/-!
# Slot royalties
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall AG FieldSetup MGL Filigree
open Supply PIT Cuisine Stereo Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

abbrev piece (P : Site l y) (x : Qty) (b : Bool) : Qty := part (twin P) b x

lemma piece_coord (h : P.Good) (x : Qty) (b : Bool) {c : Col} (hc : c ∈ P.side b) :
    piece P x b c = x c := by
  apply ite_eq_left
  apply Finset.mem_singleton.mpr
  cases b
  · exact h.slot_x hc
  · exact h.slot_y hc

lemma piece_add (P : Site l y) (x y : Qty) (b : Bool) :
    piece P (x+y) b = piece P x b + piece P y b := by
  funext i
  simp [piece,part, Qty.onSlots, ite_add_ite]

lemma piece_pack (h : P.Good) (x : Qty) (b : Bool) :
    pack (P.side b) (piece P x b) = pack (P.side b) x := by
  funext i
  rw [pack_apply, pack_apply,piece_coord h x b i.property]

lemma polar_pack (P : Site l y) (G : Face) (x : Qty) :
    P.polar G (pack G x) = ∑ c ∈ G, (x c : ℝ) • S.clock.len (P.t.colors c) := by
  rw [P.polar_sum]
  simp only [pack_apply]
  exact Finset.sum_attach G (fun c => (x c : ℝ) • S.clock.len (P.t.colors c))

abbrev reach (P : Site l y) (b : Bool) (x : Qty) :=
  P.span (P.side b) (pack (P.side b) x)

abbrev vector (P : Site l y) (x y : Qty) :=
  reach P false x + reach P true y

lemma vector_piece (h : P.Good) (x : Qty) :
    vector P (piece P x false) (piece P x true) = span S P.F P.t.colors x := by
  simp only [vector, reach, piece_pack h]
  have e : pack P.F x = fun i : P.F => (x i : ℝ) := funext (pack_apply x)
  rw [span, ← e]
  change P.span P.X (pack P.X x) + P.span P.Y (pack P.Y x) = P.span P.F (pack P.F x)
  rw [Site.span, Site.span, Site.span]
  simp only [LinearMap.comp_apply]
  rw [← map_add, polar_pack, polar_pack, polar_pack, Finset.sum_union h.disjoint]

lemma area_self (Ω : Worth.Mask S) : Worth.mass Ω Ω = area Ω := by
  rw [Worth.mass, inf_idem]
  rfl

section

variable {H : Head P}

namespace Policy
variable (q : Policy H) (b : Bool)

/-- Invoice expressed on a pair of unilateral pitches. -/
def earns (Ω : Worth.Mask S) (x y : Qty) (z : ℚ) :=
  royalty H.rise q.lounge.weave (q.mark b) P.s.w q.j (vector P x y) z Ω

lemma earns_piece (h : P.Good) (Ω : Worth.Mask S) (x : Qty) (z : ℚ) :
    q.earns b Ω (piece P x false) (piece P x true) z = q.invoice b x z Ω := by
  rw [earns, vector_piece h]
  rfl

lemma earns_eq (a : Airspace P.s) (ha : a.Valid) (Ω : Worth.Mask S) :
    q.earns b Ω = fun x y (z : ℚ) =>
      Worth.mass Ω Ω *
        (Ribbon.gross P.s q.j (vector P x y) -
         Ribbon.loss a q.lounge.weave (q.mark b).mass q.j (vector P x y) z) := by
  rw [area_self, Ribbon.loss_debit a q.lounge.weave ha]
  rfl

def legRate (b : Bool) :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.μ ((l.setting Unit).plaques.diagram ⁻¹' (q.commission b).U)

lemma legRate_eq [HaveLocale] : q.legRate b = (q.mark b).mass := by
  let := (l.setting Unit).action
  change (l.setting Unit).plaques.μ ((l.setting Unit).plaques.diagram ⁻¹' (q.mark b).coin l) = _
  rw [(q.mark b).diagram_preimage_coin l,(q.mark b).coin_mass l]

end Policy

def residual (q : Policy H) (b : Bool) (x : Qty) :=
  piece P x b - overhead q.L q.j b

/-- At a pitch (`x` total; `u` billed yaw on *this* side),
both width and margin live; even if paying a flat buffer fee. -/
structure Lit (q : Policy H) (e : Book H) (b : Bool) (x : Qty) (u : ℚ) : Prop where
  xp : XP.Live (P.side b) q.A (piece P x b) u
  gross : (e.Q b).ledger.live (piece P x b) (e.ray b u)
  margin : (e.Q b).ledger.live (residual q b x) (e.ray b u)
  flat : (e.Q b).ledger.live (piece P x b) (e.ray b u + e.bump b)
  extra : (e.Q b).ledger.live (residual q b x) (e.ray b u + e.bump b)

def Funded (q : Policy H) (e : Book H) (b : Bool) (x : Qty) (z : ℚ) : Prop :=
  ∀ u ∈ Icc 0 (z + 2 * e.d), ∀ c, Lit q e c x (yaw b u c)

variable [HaveLocale] {q : Policy H} {b : Bool} {x : Qty} {z : ℚ} {W : ℝ}

lemma Book.Posted.funded {e : Book H} (s : e.Posted q W)
    (h : Room q.L q.j q.a b x z e.d) : Funded q e b x z := by
  intro u hu c
  have a := live_mono (h u hu c).1 s.wider.le
  have a' := live_mono (h u hu c).2 s.wider.le
  exact ⟨a,s.live c a,s.live c a',s.live_bump c a,s.live_bump c a'⟩

lemma Series.funded {r : ℕ → Book H} (h : Series r q W) (hx : q.letAt b x z) :
    ∀ᶠ i in atTop, Funded q (r i) b x z :=
  (h.room hx).mono fun i => (h.posted i).funded

omit [HaveLocale] in
lemma Series.earns {r : ℕ → Book H} (h : Series r q W) (Ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ u, |u - z| ≤ 2 * (r i).d →
      |q.earns b Ω (piece P x false) (piece P x true) u - q.invoice b x z Ω| < ε := by
  simpa only [q.earns_piece b h.signed.shelf.good Ω] using h.income b x z Ω he

end

/-- Slot's pole. -/
abbrev pole (s : Spire l) (b : Bool) (x : s.Pair) :=
  if b then x.2 else x.1

lemma pole_link {s : Spire l} {x : s.Pair} {r f}
    (hx : x.1.Link x.2 s.w r f) (b : Bool) :
    (pole s (!b) x).Link (pole s b x) s.w r (toward b f) := by
  cases b
  · exact link_inv hx
  · exact hx

namespace Book

variable {H : Head P} (e : Book H)

/-- Slot province fee for a billed yaw. -/
def bill (b : Bool) (z : ℚ) : H.k.province.O.Fee :=
  (H.price b (e.rig b)).read (cost (e.ray b z))

def unit (q : Policy H) (b : Bool) : P.s.q.Pair → ℝ :=
  (q.commission b).toll e.n

namespace Posted
variable [HaveLocale] {e} {q : Policy H} {W : ℝ}
  (s : e.Posted q W) (b : Bool)
include s

lemma unit_bounds (x) : e.unit q b x ∈ Icc 0 e.scale :=
  (s.toSigned.backed b).bounds s.relay.ordinary e.n _

lemma read (z : ℚ) (x : P.s.Pair) :
    e.bill b z (H.k.province.site _ (pole P.s b x)) =
      (z : ℝ) * e.unit q b (pole P.s b x) := by
  rw [Book.bill, s.bill]
  rfl

lemma transfer {b : Bool} {z z' : ℚ} {Ω : Worth.Mask S} (hp : q.passage b z z' Ω) :
    ∃ θ : ℝ, 0 < θ ∧ q.j ≤ ((z : ℝ) - z') * θ ∧
      ∀ ⦃r⦄, 0 < r → ∀ (x : P.s.Pair) f, f ∈ (Ω : Set _) →
        x.1.Link x.2 P.s.w r f →
        θ * r < e.unit q (!b) (pole P.s (!b) x) →
        θ * r ≤ e.unit q b (pole P.s b x) := by
  obtain ⟨θ,pos,le,move⟩ := s.toSigned.carries hp
  refine ⟨θ,pos,le,fun r hr x f hf l gt => ?_⟩
  have m := move f (subset_closure hf) e.n hr (pole_link l b)
  exact (le_min le_rfl gt.le).trans m

end Posted
end Book

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
