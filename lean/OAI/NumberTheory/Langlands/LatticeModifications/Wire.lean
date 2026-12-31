module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Thermostat
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Under
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Waste
import OAI.NumberTheory.Langlands.LatticeModifications.Views

/-!
# Cost comparisons in a stove by quotient wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable (s : Stove)

abbrev c (k) := (s.A k).c

structure Wire where
  v : s.K
  a : s.N
  b : ∀ k, (s.A k).N
  p : Mor (s.F v) a
  q : ∀ k, Mor (s.J k v) (b k)

namespace Wire

variable {s} {X Y : s.Wire}

structure Full (X : s.Wire) : Prop where
  a : s.G.Full X.p
  b : ∀ᶠ k in s.V.f, (s.c k).Full (X.q k)

structure Tracks (X Y : s.Wire) (f : Mor X.v Y.v)
    (g : Mor X.a Y.a) (h : ∀ k, Mor (X.b k) (Y.b k)) : Prop where
  a : s.F.map f ≫ₐ Y.p = X.p ≫ₐ g
  b : ∀ᶠ k in s.V.f, (s.J k).map f ≫ₐ Y.q k = X.q k ≫ₐ h k

variable {M : s.Press}

abbrev Cuts (X : s.Wire) := ∀ k, (s.c k).Cut (X.b k)

def Runs (X : s.Wire) (M : s.Press) (A : s.G.Cut X.a) (B : X.Cuts) : Prop :=
  s.D.sal A ∧ ∃ t, M.View X.v (s.G.comap X.p A) t ∧
    ∀ᶠ k in s.V.f, (s.c k).map (X.q k) (t k) = B k

def ShowsCut (X : s.Wire) (M : s.Press) (A : s.G.Cut X.a) (B : X.Cuts)
    (e : s.ι → ℝ) : Prop :=
  s.D.sal A ∧ ∃ t, M.View X.v (s.G.comap X.p A) t ∧
    ∀ᶠ k in s.V.f, gap (t k) ((s.c k).comap (X.q k) (B k)) / (s.c k).W ≤ e k

def Shows (X : s.Wire) (M : s.Press) (e : s.ι → ℝ) : Prop :=
  ∃ t, M.View X.v (s.G.comap X.p ⊥) t ∧
    ∀ᶠ k in s.V.f, dist (t k) ((s.c k).comap (X.q k) ⊥) / (s.c k).W ≤ e k

variable {A : s.G.Cut X.a} {B : X.Cuts} {e : s.ι → ℝ}

lemma Shows.cut (h : X.Shows M e) : X.ShowsCut M ⊥ (fun _ => ⊥) e := by
  obtain ⟨t,v,k⟩ := h
  refine ⟨s.D.bot _,t,v,k.mono fun i z => ?_⟩
  exact (div_le_div_of_nonneg_right ((s.c i).gap_le_dist ..) (s.c i).pos.le).trans z

lemma runs (M : s.Press) (h : s.D.sal A) : ∃ B, X.Runs M A B := by
  obtain ⟨t,v⟩ := M.views X.v (s.G.comap X.p A)
  exact ⟨_,h,t,v,.of_forall fun _ => rfl⟩

lemma Runs.shows (h : X.Runs M A B) : X.ShowsCut M A B (fun _ => 0) := by
  obtain ⟨sal,t,v,k⟩ := h
  refine ⟨sal,t,v,k.mono fun i z => ?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (s.c i).pos.le
  rw [(s.c i).gap_def, inf_eq_left.mpr (((s.c i).map_le _).mp z.le), sub_self]

lemma Full.top (M : s.Press) (h : X.Full) : X.Runs M ⊤ (fun _ => ⊤) := by
  have q : s.G.comap X.p ⊤ = ⊤ := top_unique ((s.G.map_le _).mp le_top)
  exact ⟨s.D.top _,_,by rw [q]; exact M.view_top _, h.b⟩

private lemma lim {t} (hx : X.Full) (ha : s.D.sal A)
    (v : M.View X.v (s.G.comap X.p A) t) :
    Tendsto (fun k => (s.c k).shortfall (t k)) s.V.f (𝓝 (s.G.shortfall A)) := by
  rw [← hx.a.shortfall_comap A]
  simp only [Palet.shortfall, sub_div]
  exact ((M.view_top X.v).size (s.D.top _)).sub (v.size (s.D.comap _ ha))

lemma Runs.shortfall (h : X.Runs M A B) (hx : X.Full) :
    Under s.V (fun _ => 0)
      (fun k => (s.c k).shortfall (B k)) (fun _ => s.G.shortfall A) := by
  obtain ⟨sal,t,v,eq⟩ := h
  apply (Under.of_limit (lim hx sal v) le_rfl).via
  filter_upwards [eq,hx.b] with k eq hk
  rw [← eq]
  exact sub_le_sub (sub_le_sub (hk.shortfall_map _) le_rfl) le_rfl

end Wire
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y X' Y' : N}

lemma shortfall_bot (X : N) : G.shortfall (⊥ : G.Cut X) = G.rank X := by
  simp [shortfall, G.size_top, G.size_bot, G.pos.ne']

lemma shortfall_sub (A B : G.Cut X) :
    G.shortfall A - G.shortfall B ≤ dist A B / G.W := by
  rw [shortfall, shortfall, ← sub_div, sub_sub_sub_cancel_left, dist_comm]
  exact div_le_div_of_nonneg_right
    ((G.size_sub_le_gap ..).trans (G.gap_le_dist ..)) G.pos.le


lemma cost_sub (A) (f : Mor X Y) (B S) :
    G.cost A f B / G.W - G.cost A f S / G.W ≤ gap S B / G.W := by
  rw [← sub_div, G.cost_gap, G.cost_gap]
  apply div_le_div_of_nonneg_right _ G.pos.le
  rw [sub_le_iff_le_add']
  exact gap_triangle ..

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
open Filter Topology
open scoped Ac

variable {s : Stove} {M : s.Press} {X Y : s.Wire}
variable {e : s.ι → ℝ}

lemma Shows.rank (h : X.Shows M e) (hx : X.Full) :
    Close s.V e (fun k => (s.c k).rank (X.b k)) (fun _ => s.G.rank X.a) := by
  obtain ⟨t,v,k⟩ := h
  have l := lim hx (s.D.bot _) v
  rw [s.G.shortfall_bot] at l
  apply (Close.of_limit l).via
  filter_upwards [hx.b,k] with i hi z
  erw [sub_sub_sub_cancel_right, show (s.A i).g.rank (X.b i) = _ from
    ((s.c i).shortfall_bot (X.b i)).symm, ← hi.shortfall_comap, sub_zero]
  rw [abs_sub_le_iff]
  exact ⟨((s.c i).shortfall_sub ..).trans (by rwa [dist_comm]), ((s.c i).shortfall_sub ..).trans z⟩

variable {f : Mor X.v Y.v} {g : Mor X.a Y.a} {h : ∀ k, Mor (X.b k) (Y.b k)}

lemma Tracks.price (sq : X.Tracks Y f g h) (hx : X.Full)
    {A B S T} (run : X.Runs M A B) (out : Y.ShowsCut M S T e) :
    Under s.V e (fun k => (s.c k).cost (B k) (h k) (T k) / (s.c k).W)
      (fun _ => s.G.cost A g S / s.G.W) := by
  obtain ⟨s₁,a,v₁,h₁⟩ := run
  obtain ⟨s₂,b,v₂,h₂⟩ := out
  obtain ⟨r,le,lim⟩ := v₁.cost v₂ (s.D.comap _ s₁) (s.D.comap _ s₂) f
  rw [s.G.cost_quotient _ sq.a, hx.a.image] at le
  apply (Under.of_limit lim le).via
  filter_upwards [h₁,h₂,sq.b] with k q d t
  rw [sub_zero, sub_right_comm, sub_le_sub_iff_right, sub_le_comm, ← q, ← (s.c k).cost_quotient _ t]
  exact ((s.c k).cost_sub ..).trans d

lemma Tracks.cost (sq : X.Tracks Y f g h) (hx : X.Full) (out : Y.Shows M e) :
    Under s.V e (fun k => (s.c k).counter.cost (h k)) (fun _ => s.G.counter.cost g) :=
  sq.price hx (hx.top M) out.cut

lemma Tracks.loss (sq : X.Tracks Y f g h) (hx : X.Full)
    (input : X.Shows M e) {d} (out : Y.Shows M d) :
    Under s.V (fun i => e i + d i) (fun _ => s.G.counter.loss g)
      (fun k => (s.c k).counter.loss (h k)) :=
  (input.rank hx).2.sub (sq.cost hx out)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
