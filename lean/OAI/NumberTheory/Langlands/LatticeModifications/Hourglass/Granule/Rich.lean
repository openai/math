module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Bulb
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Fill
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Reserve
import OAI.NumberTheory.Langlands.Settlement

/-!
# From priority gaps to belts for every actual badge

Reserve the gap fillers for all actual badges. Everything requested
in one lane, for a fixed scheme, depends only on the lane name
and the three dials of the paint recipes. Thus even the IDs are eventually
covered by the reserve dial. The size of the belt is set by the last of
the three earlier dials.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule

open Supply Easel Finset Filter

variable {S : Scheme} {d : Draft} {T : Tray} {a : Form}

def belt (h : Dials) (a : Form) : Belt :=
  ⟨h.v, fun j => (a.fill (mesh h.n / h.v.val) j).badge⟩

-- ID bound for the fillers for a single actual badge.
def price (h : Dials) (β : Badge) : ℕ :=
  (belt h (Function.invFun Form.badge β)).all.sup Badge.id

-- ID bound for the fillers in an entire lane.
def fund (S : Scheme) (lane : ℕ) (h : Dials) : ℕ :=
  let pool := (Lane.tokens ⟨h.n, lane, S.face⟩).biUnion fun t => (S.brush h t).badges
  pool.sup (price h)

lemma covered (l : S.Legible d T) {p} (m : p ∈ T)
    (k : fund S p.name (dials d) < d.get 5)
    (t : a.token ∈ p.lane.tokens) (c : a.col = S.col)
    (w : a.badge ∈ (S.brush (dials d) a.token).badges) (j) :
    (belt (dials d) a).bead j ∈ T.badges := by
  have lane : (⟨(dials d).n, p.name, S.face⟩ : Lane) = p.lane := by
    rw [← l.draft _ m, ← l.shape _ m]; rfl
  have h : ((belt (dials d) a).bead j).id < p.draft.get 5 := by
    rw [l.draft _ m]
    refine lt_of_le_of_lt (le_trans (b := price (dials d) a.badge) ?_ ?_) k
    · rw [price, Function.leftInverse_invFun Form.badge_inj a]
      exact le_sup (f := Badge.id) (mem_image_of_mem _ (mem_univ j))
    · unfold fund
      rw [lane]
      exact le_sup (f := price (dials d)) (mem_biUnion.mpr ⟨_, t, w⟩)
  refine mem_biUnion.mpr ⟨_, m, mem_union_right _ (mem_union_right _ ?_)⟩
  refine mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_preimage.mpr (mem_range.mpr h), (Lane.listed t).name, ?_⟩)
  change a.col ∈ p.shape
  rw [l.shape _ m]
  exact mem_singleton.mpr c

lemma represent {β} (m : β ∈ actual S d T) :
    ∃ a : Form, β = a.badge ∧ a.Low ∧ a.col = S.col ∧
      a.token ∈ T.kit.tokens ∧ a.badge ∈ (S.brush (dials d) a.token).badges := by
  obtain ⟨t, u, v⟩ := mem_biUnion.mp m
  obtain ⟨p, j, q, rfl⟩ := Brush.core v
  obtain ⟨_, _, b⟩ := Tray.tokens_iff.mp u
  exact ⟨⟨t, p, j, S.col, q⟩, rfl, b.role.trans b.n.ge, rfl, u, v⟩

lemma rich_of_funded (g : Gap) (l : S.Legible d T)
    (k : ∀ p ∈ T, fund S p.name (dials d) < d.get 5) : Rich S d T := by
  intro β m
  obtain ⟨a, rfl, low, c, t, w⟩ := represent m
  obtain ⟨p, r, u⟩ := mem_biUnion.mp t
  refine ⟨belt (dials d) a, {
    count := rfl
    inj := fun i j h => Fin.ext (congrArg Form.copyNo (Form.badge_inj h))
    mem := covered l r (k p r) u c w
    col := fun _ => c
    width := ?_
    fresh := ?_
    below := fun _ => .inr ⟨rfl, Request.exp_lt.mpr (g a low _ _).1⟩
    above := ?_ }⟩
  · intro j
    exact ite_eq_left (div_pos (mesh_pos _) (Nat.cast_pos.mpr (dials d).v.2))
  · intro j h
    obtain ⟨b, e, lb, -⟩ := represent h
    cases Form.badge_inj e
    exact a.high _ _ lb
  · intro j x s
    obtain ⟨b, rfl, lb, -⟩ := represent s
    rintro (h | ⟨h, e⟩)
    · exact .inl h
    · exact .inr ⟨h, Request.exp_lt.mpr ((g a low _ _).2 b lb (Request.exp_lt.mp e))⟩

variable {I : Type} {U : UFrame I} {D : Deck U} {t : Tempo U}

-- As in ../../Easel/Scheme/Reserve (lemma beyond there is private).
lemma beyond {s : Design U} (v : s.Valid) (f : Dials → ℕ) :
    ∀ᶠ i in U.f, f (dials (s.seq i)) < (s.seq i).get 5 := by
  obtain ⟨e, m, -, -, r⟩ := v.timing
  refine fresh_above ?_ (r 5).2
  filter_upwards [(r 0).1.mono (m (show 1 ≤ 5 by decide)),
    (r 3).1.mono (m (show 4 ≤ 5 by decide)), (r 4).1] with i n b c
  filter_upwards [n, b, c] with j n b c
  exact congrArg f (Dials.mk.injEq .. |>.mpr ⟨n, b, Subtype.ext (congrArg Nat.succ c)⟩)

public lemma rich (g : Gap) (c : S.Choir D t) :
    ∀ᶠ i in U.f, Rich S (t.design.seq i) (D.tray i) := by
  filter_upwards [c.legible, (eventually_all_finset D).mpr fun a _ =>
    beyond c.valid_tempo.design (fund S a.name)] with i l k
  refine rich_of_funded g l ?_
  intro p m
  obtain ⟨_, j, rfl⟩ := mem_image.mp m
  exact k _ j

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule
