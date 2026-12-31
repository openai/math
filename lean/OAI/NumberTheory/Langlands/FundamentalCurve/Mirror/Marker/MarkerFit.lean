module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fill.MarkerExtract

/-!
# Extract coordinates in a measured category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Marker

variable [Division] [TorsionData] [Phases]
variable {C : Ac.{0}} [Abel C] [Space C] {X : C} {n : Type} {W : Range n}
    {A : Curves n X}

lemma High.threshold (h : High W A) :
    ∃ Q : (n → ℤ) → ℤ, (∀ p, p ≠ 0 → 0 < Q p) ∧
      ∀ p, p ≠ 0 → ∀ d, W p d ↔ Q p ≤ d := by
  have ex p (hp : p ≠ 0) := Int.exists_least_of_bdd
    ⟨(0:ℤ), fun _ hd => (h.pos hp hd).le⟩ (h.exists_width p hp)
  choose! Q hQ hm using ex
  refine ⟨Q, fun p hp => h.pos hp (hQ p hp), fun p hp d => ⟨hm p hp d, ?_⟩⟩
  intro hd
  induction d, hd using Int.leInduction with
  | base => exact hQ p hp
  | succ d hd ih => exact h.step hp ih

def words (a : Tape P X) : Fill.Words (Mor X X) where
  carrier := { f | ∀ x, (fun s => f s x) ∈ a }
  zero_mem' x := by simp; exact a.zero_mem
  add_mem' {f g} hf hg x := by simp; exact a.add_mem (hf x) (hg x)
  smul_mem' c f hf x := by simp; exact tape_smul a c (hf x)

open Classical in
def book (A : Curves n X) (p : n → ℤ) : Fill.Book (Mor X X) :=
  if p = 0 then Fill.bare else fun d u => words (A p d u)

lemma mem_book {p} (hp : p ≠ 0) {d u f} :
    f ∈ book A p d u ↔ ∀ x, (fun s => f s x) ∈ A p d u := by
  rw [book, ite_eq_right hp]; rfl

omit [Division] [TorsionData] [Phases] [Space C] in
lemma from_grid {Y J : Type} [Fintype J] {a : Tape Y X} (t : J → Y)
    (h : Function.Bijective (fun x j => a.val (t j) x)) (c : J → Mor X X) :
    ∃ f : Y → Mor X X, (∀ x, (fun s => f s x) ∈ a) ∧ ∀ i, f (t i) = c i := by
  let e := ((lift_iso _).mpr h).iso
  let u := bipro.lift c ≫ₐ e.inv
  refine ⟨fun s => u ≫ₐ a.val s,
    fun x => ⟨u x,funext fun s => (Mor.seq_apply _ _ _).symm⟩,fun i => ?_⟩
  have eq : a.val (t i) = e.hom ≫ₐ bipro.proj _ i :=
    (bipro.lift_proj (fun j => a.val (t j)) i).symm
  dsimp only
  rw [eq]
  simp [u,Mor.seq_assoc]

lemma High.chapter (h : High W A) {p d} (hp : p ≠ 0) (hd : W p d) :
    Fill.Chapter (book A p) d where
  fits u := {
    interp n x := by
      obtain ⟨f,hf,he⟩ := from_grid n.t (h.perfect hp hd u _ n.card.symm n.inj) x
      exact ⟨_, (mem_book hp).2 hf, he⟩
    uniq n f g hf hg he := by
      funext s
      refine Mor.ext (fun x => ?_)
      exact congrFun (Perfect.ext (h.perfect hp hd _) n.card.symm n.inj
        ((mem_book hp).1 hf x) ((mem_book hp).1 hg x) (fun i => by rw [he])) s
  }
  put_mem hf a := (mem_book hp).2 (fun x => by
    simpa [Fill.put,sub_eq_add_neg] using h.mul hp hd ((mem_book hp).1 hf x) (-a))
  shift hf a := (mem_book hp).2 (fun x => h.translate hp hd ((mem_book hp).1 hf x) a)
  deck hf s l hl := by
    refine Mor.ext (fun x => ?_)
    simpa using h.deck hp hd ((mem_book hp).1 hf x) s hl
  right hf c := (mem_book hp).2 (fun x => by simpa using (mem_book hp).1 hf (c x))

variable [UnaryLaws]

lemma book_of_line {p d u} {f : P → Mor X X}
    (hf : ∀ x, Line A p d u (fun s => f s x)) :
    f ∈ book A p d u := by
  by_cases hp : p = 0
  · rw [book, ite_eq_left hp]
    let L (i : El X × (El X →ₗ[K0] K0)) : Mor X X →ₗ[K0] K0 :=
      { toFun g := i.2 (g i.1)
        map_add' := by simp
        map_smul' := by simp }
    refine Fill.mem_bare L ?_ (fun i => (hf i.1).scalar hp i.2)
    intro a b he
    refine Mor.ext (fun x => ?_)
    refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K0 _).mp (fun l => ?_))
    rw [map_sub,sub_eq_zero]
    exact he (x,l)
  · exact (mem_book hp).2 (fun x => (hf x).mem hp)

lemma Surface.grid_book {p q d e} (hp : p ≠ 0) (hq : q ≠ 0) {S} (h : Surface A p q d e S) :
    Fill.SurfaceAt (book A p d 0) (book A q e 0) (book A (p+q) (d+e)) d e := by
  intro n m x
  obtain ⟨f,hf,he⟩ := from_grid _ (h.grid n.card.symm m.card.symm n.inj m.inj)
    (Function.uncurry x)
  exact ⟨fun s t => f ![s,t],
    fun t => (mem_book hp).2 (fun z => h.row (hf z) t),
    fun s => (mem_book hq).2 (fun z => h.col (hf z) s),
    fun a b => book_of_line (fun z => h.diag (hf z) a b),
    fun i j => he (i,j)⟩

theorem law [TorsionLaws] [PhaseLaws] [Compatible] : Law where
  fit h s := by
    obtain ⟨Q,hQ,q⟩ := h.threshold
    refine Exists.elim (Fill.extract (book _) Q (by simp [book]) hQ
      (fun p hp d hd => h.chapter hp ((q p hp d).2 hd)) ?inv ?grid) ?done
    case done =>
      rintro F ⟨hF,hu,hm⟩
      exact ⟨F,hF,fun hp x => (Mor.isUnit_iff _).1 (hu _ hp x),
        fun hp hd _ _ _ hg x => by
          simpa using (mem_book hp).1 (hm _ hp _ ((q _ hp _).1 hd) _ _ _ hg) x⟩
    · intro p hp d hd he u f hf
      have hn := neg_ne_zero.mpr hp
      exact (mem_book hn).2 (fun x => h.negate hp ((q p hp d).2 hd) ((q _ hn d).2 he)
        ((mem_book hp).1 hf x))
    · intro p r hp hr
      obtain ⟨d,e,hd,he,hm,S,hS⟩ := s p r hp hr
      exact ⟨d,e,(q _ hp _).1 hd,(q _ hr _).1 he,fun hz => (q _ hz _).1 (hm hz),
        hS.grid_book hp hr⟩

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
