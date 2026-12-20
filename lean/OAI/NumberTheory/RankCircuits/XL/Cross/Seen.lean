module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Columns
public import OAI.NumberTheory.RankCircuits.XL.Cross.Detection
public import OAI.NumberTheory.RankCircuits.XL.Auto.Central

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]}
    {A : Set (Hue p)} {U : Level}

theorem card_hue : Nat.card (Hue p) = p.val + 1 := by
  change Nat.card (Option (ZMod p.val)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

theorem spare (hp : 3 ≤ p.val) (x y z : Hue p) :
    ({x,y,z}ᶜ : Set (Hue p)).Nonempty := by
  refine Set.nonempty_compl.mpr (fun e => ?_)
  have h := Set.ncard_insert_le x {y,z}
  rw [e, Set.ncard_univ, card_hue] at h
  have k := Set.ncard_insert_le y {z}
  rw [Set.ncard_singleton] at k
  omega

theorem avoid (hp : 3 ≤ p.val) (Y : Chord) :
    ∃ A : Set (Hue p), A.Nonempty ∧ Y.inside Aᶜ := by
  refine ⟨_, spare hp (hue p Y.g Y.x) (hue p Y.g Y.y) ∞, ?_⟩
  simp [Chord.inside]

/-- The symbol is the localized version of the picture on the palette. -/
def Seen (A : Set (Hue p)) (s : SymH p t) (F : Chord → Divs p) : Prop :=
  ∃ s', proj p t s' = s.val ∧ ∀ X : Chord, X.inside A → s' X.g X.x X.y = F X

namespace Seen

variable {s u : SymH p t} {F G : Chord → Divs p}

theorem match_of (h : Seen A s F) (k : Seen A u G)
    (d : Diagnostic p t) (ne : A.Nonempty) (e : ∀ X, X.inside A → F X = G X) :
    s = u := by
  obtain ⟨s',es,f⟩ := h
  obtain ⟨u',eu,g⟩ := k
  refine SymH.ext (es.symm.trans (((palette ne).proj_unique d s' u' ?_).trans eu))
  intro a x y hx hy
  have i : (Chord.mk a x y).inside A := ⟨hx,hy⟩
  exact (f _ i).trans ((e _ i).trans (g _ i).symm)

theorem actual (A : Set (Hue p)) (s : SymH p t) :
    Seen A s (fun X => s.val X.g X.x X.y) :=
  ⟨_,s.localized_val.proj_eq,fun _ _ => rfl⟩

theorem add (h : Seen A s F) (k : Seen A u G) :
    Seen A (s + u) (fun X => F X + G X) := by
  obtain ⟨s',es,f⟩ := h
  obtain ⟨u',eu,g⟩ := k
  exact ⟨s'+u', by rw [map_add, es, eu, map_add],
    fun X i => congrArg₂ (·+·) (f X i) (g X i)⟩

theorem smul (h : Seen A s F) (z : ℤ_[p]) :
    Seen A (z • s) (fun X => z • F X) := by
  obtain ⟨s',es,f⟩ := h
  exact ⟨z • s', by rw [map_smul, es, map_smul],
    fun X i => congrArg (z • ·) (f X i)⟩

theorem sum {ι : Type} [Fintype ι] {w : ι → SymH p t} {f : ι → Chord → Divs p}
    (h : ∀ i, Seen A (w i) (f i)) :
    Seen A (∑ i, w i) (fun X => ∑ i, f i X) := by
  choose v ev g using h
  refine ⟨∑ i, v i, by simp only [map_sum, ev], fun X i => ?_⟩
  rw [← Symb.value_apply (R := ℤ_[p]), map_sum]
  exact Finset.sum_congr rfl fun _ _ => g _ X i

theorem shift (h : Seen A s F) {a : GA} (ha : a ∈ gray p) :
    Seen A (a • s) (fun X => F (X.shift a)) := by
  obtain ⟨s',es,f⟩ := h
  exact ⟨a • s', by rw [proj_shift, es, SymH.val_shift],
    fun X i => f _ ((Chord.inside_shift ha).mpr i)⟩

end Seen

/-- What a column should look like on every disjoint palette. -/
def Pictures (U : Level) (Y : Chord) (b : Divs p) (s : SymH p t) : Prop :=
  ∀ A : Set (Hue p), Y.inside Aᶜ → Seen A s (fun X => kernel U X Y • b)

theorem kernel_visible (hu : TameLevel p U) {Y : Chord} (hy : Y.inside Aᶜ) (b : Divs p) :
    Visible (fun g x => hue p g x ∈ A) (fun g x y => kernel U ⟨g,x,y⟩ Y • b) where
  chain _ _ _ _ i j k := by rw [← add_smul, kernel_chain_left Y (tame_gray hu) i j k hy]
  rat γ g x y _ _ :=
    congrArg (· • b) (kernel_move_left U ⟨g,x,y⟩ Y γ)
  smooth := by
    filter_upwards [hu.good.isOpen_ga.mem_nhds U.ga.one_mem] with a ha g x y _ _
    exact congrArg (· • b) (kernel_shift_left U ⟨g,x,y⟩ Y ha)
  bound := by
    obtain ⟨m,e⟩ := Divs.torsion p b
    exact ⟨p.val ^ m, pow_ne_zero _ p.property.ne_zero,
      fun _ _ _ _ _ => by rw [smul_comm, e, smul_zero]⟩

theorem exists_pictures (hp : 3 ≤ p.val) (d : Diagnostic p t)
    (hu : TameLevel p U) (Y : Chord) (b : Divs p) :
    ∃ s : SymH p t, Fixed U s ∧ Pictures U Y b s := by
  let a := hue p Y.g Y.x
  let c := hue p Y.g Y.y
  let B : Set (Hue p) := {a,c}ᶜ
  have ne : B.Nonempty := by
    simpa only [Set.insert_eq_of_mem (Set.mem_singleton c)] using spare hp a c c
  have hy : Y.inside Bᶜ := by simp [Chord.inside, B, a, c]
  obtain ⟨s,e⟩ := (palette ne).extend (kernel_visible hu hy b)
  have val (X : Chord) (i : X.inside B) :
      s X.g X.x X.y = kernel U X Y • b :=
    e _ _ _ i.1 i.2
  have fix : Fixed U (proj p t s) := by
    refine fixed_iff.mpr fun g hg =>
      (proj_shift t g s).symm.trans ((palette ne).proj_unique d (g • s) s ?_)
    intro v x y hx hz
    have i : (Chord.mk v x y).inside B := ⟨hx,hz⟩
    exact (val _ ((Chord.inside_shift (tame_gray hu hg)).mpr i)).trans
      ((congrArg (· • b) (kernel_shift_left _ _ _ hg)).trans (val _ i).symm)
  have cen := fix.centered hu.central (Symb.scalar_fix _)
  obtain ⟨w,ew⟩ := (SymH.exists_val _).mpr ⟨cen, proj_local t s⟩
  refine ⟨w, by rwa [← SymH.fixed_val, ew], fun A i =>
    ⟨s, ew.symm, fun X j => val X (j.mono ?_)⟩⟩
  intro z hz h
  rcases h with rfl|h
  · exact i.1 hz
  · cases Set.mem_singleton_iff.mp h
    exact i.2 hz

/-! ## Constructing columns -/

theorem exists_columns {p : Primes} (hp : 3 ≤ p.val)
    {t} (d : Diagnostic p t) : Nonempty (Columns p t) := by
  choose s fix pic using fun U => exists_pictures hp d (U := U)
  let put {U : Level} (hu : TameLevel p U) (Y : Chord) :
      Divs p →ₗ[ℤ_[p]] SymH p t :=
    { toFun := s U hu Y
      map_add' := by
        intro b c
        obtain ⟨A,n,i⟩ := avoid hp Y
        exact Seen.match_of (pic U hu Y _ A i)
          ((pic U hu Y b A i).add (pic U hu Y c A i))
          d n (fun _ _ => smul_add ..)
      map_smul' := by
        intro z b
        obtain ⟨A,n,i⟩ := avoid hp Y
        exact Seen.match_of (pic U hu Y _ A i) ((pic U hu Y b A i).smul z)
          d n (fun _ _ => smul_comm ..) }
  have view {U} (hu : TameLevel p U) (Y) (b) : Pictures U Y b (put hu Y b) :=
    pic U hu Y b
  refine ⟨⟨put, ?_, ?_, (fun hu Y b => fix _ hu Y b), ?_, ?_, ?_, ?_⟩⟩
  · -- Chain. Use a palette avoiding three colors at once.
    intro U hu b g x y z
    let A : Set (Hue p) := {hue p g x, hue p g y, hue p g z}ᶜ
    have n : A.Nonempty := spare hp ..
    have hx : hue p g x ∉ A := by simp [A]
    have hy : hue p g y ∉ A := by simp [A]
    have hz : hue p g z ∉ A := by simp [A]
    refine Seen.match_of
      ((view hu ⟨g,x,y⟩ b A ⟨hx,hy⟩).add (view hu ⟨g,y,z⟩ b A ⟨hy,hz⟩))
      (view hu ⟨g,x,z⟩ b A ⟨hx,hz⟩) d n ?_
    intro X i
    rw [← add_smul, kernel_chain_right X (tame_gray hu) hx hy hz i]
  · intro U hu Y b γ
    obtain ⟨A,n,i⟩ := avoid hp Y
    exact Seen.match_of
      (view hu _ b A ((Chord.inside_move γ).mpr i)) (view hu Y b A i)
      d n (by intro X _; rw [kernel_move_right])
  · intro U hu Y b a ha norm
    obtain ⟨A,n,i⟩ := avoid hp Y
    exact Seen.match_of ((view hu Y b A i).shift ha)
      (view hu _ b A ((Chord.inside_shift ((gray p).inv_mem ha)).mpr i))
      d n (by intro X _; rw [kernel_normal _ _ _ norm])
  · intro U V hu hv le ι _ a r Y b
    obtain ⟨A,n,i⟩ := avoid hp Y
    refine Seen.match_of
      (Seen.sum fun j => (view hv Y b A i).shift (tame_gray hu (r.mem j)))
      (view hu Y b A i) d n ?_
    intro X _
    rw [← Finset.sum_smul, kernel_trace_left X Y le r]
  · intro U V hu hv le ι _ a r Y b
    obtain ⟨A,n,i⟩ := avoid hp Y
    refine Seen.match_of
      (Seen.sum fun j => view hv _ b A
        ((Chord.inside_shift (tame_gray hu (r.mem j))).mpr i))
      (view hu Y b A i) d n ?_
    intro X _
    rw [← Finset.sum_smul, kernel_trace_right X Y le r]
  · -- Reconstruction on the red palette. Jumps already vanish if either end red.
    intro U hu ι _ k r w hw
    let A : Set (Hue p) := {∞}
    have e (l : KA) :
        Seen A (put hu (edge l) (jumpN p l w))
          (fun X => kernel U X (edge l) • jumpN p l w) := by
      by_cases h : jumpN p l w = 0
      · rw [h, map_zero]
        exact ⟨0, by rw [map_zero, map_zero], fun _ _ => (smul_zero _).symm⟩
      exact view hu (edge l) _ A (jumpN_blue p h)
    exact Seen.match_of (Seen.sum fun j => e (k j)) (Seen.actual A w)
      d (Set.singleton_nonempty _) (reconstruct_red hp hu r hw)

end OAI.NumberTheory.RankCircuits.XL.Cross
