module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Steer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Buttonroll

/-!
# Flight licensing by slice criterion
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Filter

variable {I : Type} {M : Machine I} {n : ℕ}

lemma rolled {k : I → ℕ} {P : ∀ i, Pump (M.R i) n (k i)} (i : I)
    (pw : Pairwise (fun a b => Disjoint ((P i).word a) ((P i).word b)))
    (rk : ∀ a, (M.bench i).rank ((P i).spark a ()).carrier = 1)
    (q : ButtonPass (M.R i)) (h : ∀ a, q _ ((P i).spark a ())) :
    Pressed (fun _ => q) (fun _ => (k i).factorial) (Forge.mixer (fly k P).f i) ∧
      ∃ v, (Forge.mixer (fly k P).f i).Runs (M.bench i).rank v ∧
        ∀ j, q.Wreath (k i).factorial _ (v j) := by
  obtain ⟨u,v⟩ := (P i).roll_good pw () _ (stripe_disj _) (stripe_card _)
    (fun _ => Nat.factorial_pos _) (fun _ => q) (fun a _ => ⟨rk a, h a⟩)
  exact ⟨u.mono fun _ _ _ t => t.choose_spec, v⟩

variable {D : Type} {s : Station I} {x : Qty} {φ : Flight M n}

lemma Flight.Valid.setup' (h : φ.Valid s x) {f : Entry I D}
    (hw : f.width = x) (hy : f.year = fun _ => x) :
    Schedule.SetUp s f φ.Y φ.ped :=
  ⟨hw.symm ▸ h.setup.nonneg, by rw [hw,hy]; exact h.setup.approaches, h.setup.disj,

    by rw [hy]; exact h.setup.pay, h.setup.rank, h.setup.usage⟩

lemma Flight.Valid.radii (h : φ.Valid s x) {f : Entry I D}
    (hw : f.width = x) (hy : f.year = fun _ => x) :
    Radii s φ.q f φ.Y :=
  have a := h.setup' hw hy
  ⟨a.nonneg,a.approaches,a.disj,a.pay,h.gain⟩

lemma Materials.slice [AddCommGroup D] {p : Forge M}
    {k : I → ℕ} {P : ∀ i, Pump (M.R i) (p.n + 1) (k i)}
    {E : I → Tokens} (h : Materials s p.x p.mark E P)
    {d} (l : Lanelet s d E)
    {θ : ℚ →+ Entry I D} (axis : p.Axis s θ)
    (allowed : ∀ᶠ i in s.U.f, ∀ m a, p.allow i (k i) m _ ((P i).spark a ())) :
    p.Slice s E k θ 1 (fly k P).q := by
  have v := h.valid axis.supports axis.nonneg l
  refine ⟨_, v.radii axis.width axis.year, v.setup' axis.width axis.year,
    fun m => ⟨(fly k P).f, ?_, ?_⟩⟩
  · filter_upwards [h.performs] with i a u w e
    obtain ⟨g,t⟩ := a u w e
    exact ⟨g, fun j _ => t j⟩
  rw [Forge.Presses, Forge.Runs, ← eventually_and]
  filter_upwards [allowed, h.plan, h.rank] with i a t r
  rw [show count (k i) 1 = (k i).factorial by simp [count]]
  obtain ⟨u,b⟩ := rolled i t.disj r (p.Atom s E k i (m i))
    (fun j => ⟨t.chip j, r j, a _ _⟩)
  exact ⟨u.mono fun _ _ _ h => ⟨_, h⟩, b⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
