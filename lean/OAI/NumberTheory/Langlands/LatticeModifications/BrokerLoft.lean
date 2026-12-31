module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regime

/-!
# Mintability near a chip
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


/-- Canonical chip with the given width and exponent. -/
def Chip.Bronze (x : Chip) : Prop :=
  x =
    { width := x.width, width_pos := x.width_pos
      expo := x.expo, expo_min := x.expo_min, expo_max := x.expo_max }

lemma Chip.Bronze.ext {x y : Chip} (hx : x.Bronze) (hy : y.Bronze)
    (hw : x.width = y.width) (he : x.expo = y.expo) : x = y := by
  unfold Bronze at hx hy
  refine hx.trans (Eq.trans ?_ hy.symm)
  apply Chip.ext <;> simp [hw,he]


open Finset

variable {I : Type} {U : UFrame I} {A : Badges} {x : Badge → Chip} {m : Badge → I → Micro}

lemma Flight.pewter
    (h : Flight U A x (Function.swap m)) {a b}
    (fast : FastestChip U A x m a)
    (_can : (x a).Bronze) (_b : (x b).Bronze)
    (e : m a = m b) (high : (x a).expo < (x b).expo)
    (close : ∀ d ∈ A, (x a).expo < (x d).expo → (x b).expo < (x d).expo) :
    Flight U (insert b A) x (Function.swap m) ∧ FastestChip U (insert b A) x m a := by
  let faster d d' := FasterChip U (x d) (m d) (x d') (m d')
  have big (d) : d ∈ insert b A → BigMicro U (m d) := by
    have : BigMicro U (m b) := e ▸ h.big a fast.1
    exact fun hd => (mem_insert.mp hd).elim (fun hr => hr.symm ▸ this) (h.big d)
  have first : faster a b := .inl ⟨e,high⟩
  have second d (hd : d ∈ A) (ne : d ≠ a) : faster b d := by
    rcases fast.2 d hd ne with ⟨g,s⟩|dly
    · exact .inl ⟨e.symm.trans g,close d hd s⟩
    · exact .inr (e ▸ dly)
  have cmp d (hd : d ∈ A) : faster d b ∨ faster b d := by
    by_cases eq : d = a
    · exact .inl (eq.symm ▸ first)
    exact .inr (second d hd eq)
  have fast' : FastestChip U (insert b A) x m a :=
    ⟨mem_insert_of_mem fast.1,(forall_mem_insert ..).mpr ⟨fun _ => first, fast.2⟩⟩
  have royal : Royal U (insert b A) x (Function.swap m) := by
    constructor
    intro z c hf d md ne
    have faster_cd := hf.2 d md ne
    obtain ⟨hc,cz⟩ := Badges.mem_atSlot.mp hf.1
    obtain ⟨hd,dz⟩ := Badges.mem_atSlot.mp md
    rcases mem_insert.mp hc with eq|hc
    · apply FasterChip.slimmer faster_cd (big d hd)
      rw [eq, show x b = _ from _b]
    rcases mem_insert.mp hd with eq|hd'
    · apply FasterChip.slimmer faster_cd (big d hd)
      have ca : c = a := by
        by_contra n
        exact (second c hc n).asymm (by subst d; exact faster_cd)
      rw [ca, show x a = _ from _can]
    have fastest : FastestChip U (A.atSlot z) x m c := by
      refine ⟨Badges.mem_atSlot.mpr ⟨hc,cz⟩, fun t ht => hf.2 t ?_⟩
      obtain ⟨ht,tz⟩ := Badges.mem_atSlot.mp ht
      exact Badges.mem_atSlot.mpr ⟨mem_insert_of_mem ht,tz⟩
    exact h.royal.ratio fastest (Badges.mem_atSlot.mpr ⟨hd',dz⟩) ne
  refine ⟨⟨big,?_,royal⟩, fast'⟩
  intro c hc d hd sl n
  rcases mem_insert.mp hc with rfl|hc' <;> rcases mem_insert.mp hd with rfl|hd'
  · cases n rfl
  · exact (cmp d hd').symm
  · exact cmp c hc'
  · exact h.compare _ hc' _ hd' sl n

end OAI.NumberTheory.Langlands.LatticeModifications
