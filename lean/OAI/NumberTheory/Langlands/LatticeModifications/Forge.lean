module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-! # Manufacturing a port layout -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Set Filter _root_.Topology Campaign

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

lemma pair_bounded_transfer {q : l.Quake} (x : q.Pair) (s t) (n) :
    (x.string s).Bounded n → (x.string t).Bounded n := by
  have he := x.compat.2 (Fin.last _) (Fin.last _) (by
    have hh m : ((q.shape.order m).take (q.profile m).word.length) = q.shape.order m := by
      simp [Arrangement.profile, Arrangement.word, QuakeShape.arr]
    rw [Fin.val_last,Fin.val_last, hh, hh]
    exact (List.perm_ext_iff_of_nodup (q.shape.nodup false) (q.shape.nodup true)).mpr
      (fun i => iff_of_true (q.shape.mem _ _) (q.shape.mem _ _)))
  unfold Tags.String.Bounded
  cases s <;> cases t <;> try rw [he]
  all_goals exact id

namespace Campaign

variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ}

lemma wind_cone (M : Layout l y Z)
    (h : ∀ k : Z, M.base k ∈ (y k).cone (M.reading k) p) :
    1 ∈ closure M.cone := by
  let x := Function.uncurry M.base
  have ht : Tendsto (fun t : ℝ => t • x + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (@tendsto_id ℝ (𝓝 0))).smul_const x).add_const 1
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  intro k
  exact ClockData.Drop.add_const (ClockData.smul_dropCone (h k) ht)
    (by exact_mod_cast p.property.one_lt.le) (δ := 1) zero_le_one

lemma prep_layout (ahead : ∀ q : l.Quake, q.Ahead) (cost : ℕ → ℝ) (v₀ : Venue l y)
    (h : ∀ k : Z, ∃ c d, ∀ v : Venue l y, TagSynch d (v.tag k) (v₀.tag k) →
      (v.quake k).Toll c ∧ (v.quake k).Complete) :
    ∃ M : Layout l y Z, M.At cost v₀ := by
  choose c d h using h
  have hc k := (h k v₀ (TagSynch.refl _)).1
  have hshape (k : Z) : (y k).Ordinary ∨ ∃ i j, (y k).Adjacent i j :=
    (hc k).2.imp_right (by rintro ⟨i,j,ha,_⟩; exact ⟨i,j,ha⟩)
  choose molds hm using fun k =>
    Mold.exists_bilateral (hshape k) p (max (cost k) (p.val * c k))
  have clr k := ((hm k).mono (le_max_right ..)).clear
  obtain ⟨gap, hg⟩ := (finite_range (fun k : Z =>
    ‖(molds k).base‖ + (y k).loss p (c k))).bddAbove
  obtain ⟨D,hd⟩ := (finite_range d).bddAbove
  let M : Layout l y Z :=
    ⟨fun k => (molds k).reading, fun k => (molds k).base, max gap 0⟩
  refine ⟨M,⟨fun k => (hm k).accepts, fun k => .inr ((hm k).mono (le_max_left ..)).clear,
    wind_cone M ?_,le_max_right ..⟩,D,?_⟩
  · exact fun k => (clr k).mono_margin (mul_nonneg (Nat.cast_nonneg _) (hc k).1)
  intro v hv
  have H k := h k v ((hv k).mono (hd (mem_range_self k)))
  exact {
    complete := fun k => (H k).2
    push := fun k _ _ ht _ hx s =>
      ((ahead _).read_of_shell (H k).1 ht (clr k) hx s).link
    pull := fun k _ _ ht _ s hx =>
      (ahead _).mem_shell_base (H k).1 ht (s := s) (hx.mono (add_le_add_right
        ((hg (mem_range_self k)).trans (le_max_left ..)) _)).box
    bounded := fun _ x _ _ hb s => pair_bounded_transfer x _ s _ hb }

theorem haveLayout_of_ahead (h : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (q : l.Quake), q.Ahead) :
    HaveLayout where
  make _ _ _ hv := prep_layout h _ _ fun k => by
    obtain ⟨c,d,-,-,ok⟩ := Scope.Quake.Open.local_toll (hv k k.property).orders
    refine ⟨c,d,fun v ht => ?_⟩
    exact ⟨ok (v.quake k) rfl ht.symm,(ok (v.quake k) rfl ht.symm).complete⟩

end Campaign
end OAI.NumberTheory.Langlands.LatticeModifications
