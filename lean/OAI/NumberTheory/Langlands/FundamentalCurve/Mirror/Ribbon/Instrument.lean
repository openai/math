module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.API

/-! The section instrument of an elliptic ribbon. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Ribbon

open Random

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C} (R : Ribbon X)

def cloud (d u) (A : DeckMod → Sb X) := (R.tape d u).tests id (A ∘ red)

def liftPt (x : DeckMod) : P := (red_surjective x).choose

@[simp] lemma red_liftPt (x : DeckMod) : red (liftPt x) = x := (red_surjective x).choose_spec

def inst : Instrument DeckMod (Sb X) (ℤ × P) where
  wt h := h.1
  center d := (d,0)
  mass h A := (R.cloud h.1 h.2 A).mass
  read h A x := (R.cloud h.1 h.2 A).image (liftPt x)

abbrev deg := R.inst.degree

variable {R} {d e : ℤ} {u v : P} {A : DeckMod → Sb X} {Y : C}

lemma cloud_le : R.cloud d u A ≤ R.tape d u := Tape.tests_le ..

lemma cloud_mem {f} (hf : f ∈ R.cloud d u A) (s) :
    f s ∈ A (red s) := Tape.mem_of_tests hf s

lemma has_cloud {f : P → Mor Y X} : (R.cloud d u A).has f ↔
    (R.tape d u).has f ∧ ∀ s y, f s y ∈ A (red s) := Tape.has_tests

lemma le_cloud {S} : S ≤ R.cloud d u A ↔
    ∀ f ∈ S, f ∈ R.tape d u ∧ ∀ s, f s ∈ A (red s) := Tape.le_tests_iff ..

lemma routes_cloud {ι : Type*} {S : Tape ι Y} {i g}
    (h : S.routes (R.tape d u) i g)
    (hb : ∀ f ∈ S, ∀ s, g s (f (i s)) ∈ A (red s)) :
    S.routes (R.cloud d u A) i g := h.tests hb

lemma cloud_mono : Monotone (R.cloud d u) :=
  fun _ _ h => Tape.tests_mono _ _ (fun _ => h _)

lemma le_cloud_top : R.tape d u ≤ R.cloud d u ⊤ :=
  le_cloud.mpr (fun _ h => ⟨h, by simp⟩)

@[simp] lemma mass_top : R.inst.mass (d,u) ⊤ = (R.tape d u).mass :=
  (Tape.mass_le cloud_le).antisymm (Tape.mass_le le_cloud_top)

lemma read_le : R.inst.read (d,u) A ≤ A := by
  rintro x _ ⟨y, rfl⟩
  simpa [Tape.read] using cloud_mem ((R.cloud d u A).read_mem y) (liftPt x)

variable [Phases] [Division] [TorsionData] [Space C]

namespace Law

variable (h : R.Law)
include h

omit [Measured C] [LengthComplete C] in
lemma here {f} (hf : f ∈ R.tape d u) {s t} (he : red s = red t)
    {B : Sb X} (hs : f s ∈ B) : f t ∈ B := by
  rw [show t = s + (t-s) by abel, h.deck hf _ (red_eq_iff.mp he.symm)]
  exact Space.smul_mem _ hs

lemma read_eq (d u A s) :
    R.inst.read (d,u) A (red s) = (R.cloud d u A).image s := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact h.here (cloud_le ((R.cloud d u A).read_mem x)) (red_liftPt _).symm ⟨x,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact h.here (cloud_le ((R.cloud d u A).read_mem x)) (red_liftPt _) ⟨x,rfl⟩

lemma set_mass (d u) {x B} (hle : B ≤ A x) :
    R.inst.mass (d,u) (Random.set A x B) =
      R.inst.mass (d,u) A - gap (R.inst.read (d,u) A x) B := by
  let V := R.cloud d u A
  let W := R.cloud d u (Random.set A x B)
  show W.mass = V.mass - gap (V.image (liftPt x)) B
  rw [← Tape.test_mass]
  apply le_antisymm <;> apply Tape.mass_le
  · have : W ≤ V := cloud_mono (fun y => by
      by_cases he : y = x <;> simp [Random.set, he, hle])
    exact fun f hf => Tape.mem_test.mpr ⟨this hf, by
      simpa [Random.set] using cloud_mem hf (liftPt x)⟩
  · refine le_cloud.mpr (fun f hf => ?_)
    obtain ⟨hf, hx⟩ := Tape.mem_test.mp hf
    refine ⟨cloud_le hf, fun s => ?_⟩
    by_cases he : red s = x
    · simpa [Random.set,he] using h.here (cloud_le hf)
        ((red_liftPt _).trans he.symm) hx
    · simpa [Random.set,he] using cloud_mem hf s

lemma mass_shift_le (d u A a) :
    R.inst.mass (d,u) A ≤ R.inst.mass (d,u+d*a) (fun x => A (x+red a)) := by
  refine Tape.routes.mass_le (i := fun s => s+a) (w := fun _ => aid _)
    (routes_cloud ?_ ?_) ?_
  · intro f hf; simpa using h.shift (cloud_le hf) a
  · intro f hf s; simpa using cloud_mem hf (s+a)
  · intro f _ hz
    exact funext fun s => by simpa using hz (s-a)

lemma mass_shift (d u A a) :
    R.inst.mass (d,u) A = R.inst.mass (d,u+d*a) (fun x => A (x+red a)) := by
  refine (h.mass_shift_le ..).antisymm ?_
  simpa using h.mass_shift_le d (u+d*a) (fun x => A (x+red a)) (-a)

variable [UnaryLaws]

lemma read_grow (hle : d + 2 ≤ e) : R.inst.read (d,u) A ≤ R.inst.read (e,v) A := by
  intro x
  obtain ⟨g, hg, hm⟩ := h.grow (u := u) (v := v) hle (liftPt x)
  have hm' := routes_cloud (A := A) (hm.src_mono (cloud_le (A := A)))
    (fun _ hf s => Space.smul_mem _ (cloud_mem hf s))
  rintro _ ⟨y,rfl⟩
  simpa [hg, Tape.read, inst] using Tape.value_mem (hm' _ ((R.cloud _ _ A).read_mem y)) (liftPt x)

variable [TorsionLaws]

lemma step (d u a) : R.inst.Step (d-1,u+a) (d,u) (red a) := by
  refine ⟨(sub_add_cancel d 1).symm, fun A => ?_⟩
  let V := R.cloud (d-1) (u+a) (Random.set A (red a) ⊤)
  let W := R.cloud d u (Random.set A (red a) ⊥)
  show W.mass = V.mass
  have ht (s) : thetaFn (s-a) = 0 ↔ red s = red a := by
    rw [TorsionLaws.zero_iff, red_eq_iff]
  apply le_antisymm
  · have hz (y) : W.val a y = 0 := by
      simpa [Random.set, Tape.read] using cloud_mem (W.read_mem y) a
    obtain ⟨f,hf,hw⟩ := h.divFamily (Tape.le_iff.mp cloud_le) hz
    refine Tape.has.mass (f := f) (has_cloud.mpr ⟨hf, ?_⟩) ?_
    · intro s y
      by_cases he : red s = red a
      · simp [Random.set,he]
      · rw [← Space.smul_mem_iff (mt (ht s).mp he), ← hw]
        simpa [Random.set,he,Tape.read] using cloud_mem (W.read_mem y) s
    · intro x y he
      exact W.read_injective (by ext1; simp [W,Tape.read, hw, he])
  · refine Tape.routes.mass_le (routes_cloud ((h.theta d u a).src_mono cloud_le) ?_) ?_
    · intro f hf s
      by_cases he : red s = red a
      · simp [(ht s).mpr he]
      · apply Space.smul_mem
        simpa [Random.set,he] using cloud_mem hf s
    · intro f hf hz
      apply h.zero (cloud_le hf)
      filter_upwards [(gen_add (-a)).eventually gen_not_period] with s hs
      simpa [TorsionLaws.zero_iff,sub_eq_add_neg,hs] using hz s

lemma good {c : ℝ} (m : ∀ d : ℤ, d * len C X + c ≤ (R.tape d 0).mass) :
    R.inst.Good where
  wt_center _ := rfl
  mass_mono _ _ _ he := Tape.mass_le (cloud_mono he)
  mass_super _ A B := by
    rw [add_comm (R.inst.mass _ (A ⊔ B))]
    exact Tape.tests_mod _ _ (A ∘ red) (B ∘ red)
  mass_usc p := ((R.tape p.1 p.2).tests_upperSemicontinuous id).comp
    (g := fun A => A ∘ red) (continuous_pi fun _ => continuous_apply _)
  mass_bot p := by
    let T := R.cloud p.1 p.2 ⊥
    have hz (x) : T.read x = 0 := funext fun s => by
      simpa using cloud_mem (T.read_mem x) s
    have he : (0 : Mor T.src T.src).Monic :=
      fun x y _ => T.read_injective ((hz x).trans (hz y).symm)
    exact ((len C).rk_monic he).symm.trans ((len C).rk_zero ..)
  mass_center_top := ⟨c, fun d => by simp [show R.inst.center d = (d,0) from rfl]; exact m d⟩
  read_mono _ _ _ he _ := Tape.image_mono _ (cloud_mono he)
  read_le _ _ := Ribbon.read_le
  mass_set := by
    rintro ⟨d,u⟩ A x b hb; rw [h.set_mass d u hb, gap, sub_sub_eq_add_sub]; abel
  read_compare he _ := h.read_grow he
  translate := by
    rintro ⟨d,u⟩ x; obtain ⟨a,rfl⟩ := red_surjective x
    exact ⟨(d,u-d*a), rfl, fun A => by simpa using h.mass_shift d (u-d*a) A a⟩
  exists_succ := by
    rintro ⟨d,u⟩ x
    exact ⟨_, by simpa using h.step (d+1) (u-liftPt x) (liftPt x)⟩
  exists_pred p x := ⟨_, by simpa using h.step p.1 p.2 (liftPt x)⟩
  step_one := by
    rintro ⟨d,u⟩ ⟨e,v⟩ (he : e = d+1)
    exact ⟨_, by simpa [he] using h.step e v (u-v)⟩


end Law

end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
