module

public import OAI.NumberTheory.Langlands.Recording.Console.Codec
public import OAI.NumberTheory.Langlands.Recording.Console.Bus

/-! Reading out selectors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

section
variable {C : Ac.{0}} [Abel C] {X Y A : C}

theorem capture {g : Mor X Y} {p : Mor X A} (q : Mor X A)
    {s : Mor A X} (z : s ≫ₐ g = 0) {t} (h : p = p ≫ₐ s ≫ₐ p + g ≫ₐ t) :
    Codec bip.fst ((bip.lift p q).push g.ker)
      (bip.lift (s ≫ₐ p) (s ≫ₐ q)) := by
  constructor
  · have e : bip.lift (s ≫ₐ p) (s ≫ₐ q) = s ≫ₐ bip.lift p q := by
      apply bip.ext_in <;> simp
    rw [e,Mor.range_seq]
    exact Mor.push_mono _ (Mor.range_le_ker_iff.mpr z)
  · rw [bip.lift_fst]
    refine Mor.ext fun v => ?_
    obtain ⟨x,hx,e⟩ := ((bip.lift p q).push g.ker).incl_mem v
    change g x = 0 at hx
    have b : (bip.fst : Mor (bip A A) A) ((bip.lift p q) x) = p x := by
      rw [← Mor.seq_apply,bip.lift_fst]
    simp only [Mor.seq_apply, ← e,b]
    simpa [hx] using Mor.congr h.symm x

end

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {X Y A X' Y' A' W : Room I C} [Abel C]
    {u : Cue X Y A}

theorem projects_iff (f : A.End) (S : A.Cuts) :
    A.Projects f S ↔ ∀ i j, Codec (aid _) (S i j) (f i j) := by
  constructor
  · rintro ⟨h,e⟩ i j
    rw [← e]
    have k : f i j ≫ₐ f i j = f i j := congrFun (congrFun h i) j
    refine ⟨le_rfl,?_⟩
    simp
    apply Mor.ext
    intro v
    obtain ⟨x,b⟩ := (f i j).range.incl_mem v
    rw [Mor.seq_apply, ← b]
    simpa using Mor.congr k x
  · intro h
    constructor
    · funext i j
      have v : (S i j).incl ≫ₐ f i j = (S i j).incl := by simpa using (h i j).valid
      simpa [Room.thenDo, ← Mor.seq_assoc] using
        congrArg ((S i j).lift _ (h i j).range ≫ₐ ·) v
    · intro i j
      have v : (S i j).incl ≫ₐ f i j = (S i j).incl := by simpa using (h i j).valid
      refine le_antisymm (h i j).range ?_
      simpa [v] using Mor.range_seq_le (S i j).incl (f i j)

theorem selects_iff (R : A.Relations) (p q : A.End) :
    A.Selects R p q ↔ ∀ i j, Codec bip.fst (R i j) (bip.lift (p i j) (q i j)) :=
  ⟨fun h i j => ⟨h.mem i j,by simpa using h.fixes i j⟩,
   fun h => ⟨fun i j => (h i j).range,fun i j => by simpa using (h i j).valid⟩⟩

theorem Cue.Response.selects {s} (h : u.Response A.id s) :
    A.Selects u.report (s ≫ₛ u.p) (s ≫ₛ u.q) := by
  obtain ⟨z,t,h⟩ := h
  rw [chain_id] at h
  exact (selects_iff ..).mpr fun i j => capture _ (congrFun (congrFun z i) j)
    (t := t i j) (congrFun (congrFun h i) j)

theorem first_proj {R : A.Relations} {p q} (h : A.Selects R p q) :
    A.Projects p (fun i j => bip.fst.push (R i j)) := by
  apply (projects_iff ..).mpr
  intro i j
  constructor
  · simpa [← Mor.range_seq] using Mor.push_mono bip.fst (h.mem i j)
  · simp
    apply Mor.ext
    intro v
    obtain ⟨x,hx,e⟩ := (bip.fst.push (R i j)).incl_mem v
    obtain ⟨y,rfl⟩ : ∃ y, (R i j).incl y = x := by
      change x ∈ (R i j).incl.range
      simpa using hx
    rw [Mor.seq_apply, ← e]
    simpa using Mor.congr (h.fixes i j) y

variable [Measured C] [Flex C]

theorem correct_proj {f : A.End} {S T : A.Cuts} {ε : ℝ}
    (h : A.Projects f S) (c : A.Close S T ε) :
    ∃ g, A.Projects g T ∧ A.Small (f-g) ε := by
  choose g p l using fun i j => ((projects_iff ..).mp h i j).correct (T i j)
  exact ⟨g,(projects_iff ..).mpr p, fun i j =>
    (l i j).trans (by simpa only [Sb.dist_eq] using c i j)⟩

variable [TensorMeasured C] {m : Motion I C} {L δ η ε : ℝ}

theorem Play.correct (z : Play m L δ A) (n : 0 ≤ η) {p q : A.End}
    (hp : m.shear _ p ≤ ε) (hq : m.shear _ q ≤ ε)
    {R T : A.Relations} (h : A.Selects R p q)
    (c : ∀ i j, (len C).sbDist (T i j) (R i j) ≤ η * len C (A.pair i j)) :
    ∃ a b, m.shear _ a ≤ ε + L * √η ∧ m.shear _ b ≤ ε + L * √η ∧ A.Selects T a b := by
  choose s v k using fun i j => ((selects_iff ..).mp h i j).correct (T i j)
  let a : A.End := fun i j => s i j ≫ₐ bip.fst
  let b : A.End := fun i j => s i j ≫ₐ bip.snd
  have l (i j) (f : Mor _ (A.pair i j)) :
      (len C).rk ((s i j - bip.lift (p i j) (q i j)) ≫ₐ f) ≤ η * len C (A.pair i j) := by
    refine ((len C).rk_seq_le_left ..).trans ?_
    rw [← neg_sub,Length.rk_neg]
    exact (k i j).trans (by rw [dist_comm,Sb.dist_eq]; exact c i j)
  refine ⟨a,b,z.perturb _ _ hp (z.support n ?_),z.perturb _ _ hq (z.support n ?_),
    (selects_iff ..).mpr ?_⟩
  · intro i j; simpa [a,Mor.sub_seq] using l i j bip.fst
  · intro i j; simpa [b,Mor.sub_seq] using l i j bip.snd
  · intro i j
    have w : bip.lift (a i j) (b i j) = s i j := bip.ext_in (by simp [a]) (by simp [b])
    rw [w]
    exact v i j

end OAI.NumberTheory.Langlands.Recording.Console
