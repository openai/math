module

public import OAI.NumberTheory.Langlands.PrimeAct
public import OAI.NumberTheory.Langlands.PlaceTowerComp
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
import OAI.NumberTheory.Langlands.OC.ResLoc
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap
import OAI.NumberTheory.Langlands.OC.SmallBasic
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.OC.TameBasic
import OAI.NumberTheory.Langlands.LFieldNormal

/-!
Parsing small matrices at tower sectors.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


namespace PrimeAct

variable {T : PlaceTower} {p : Nat.Primes} {n m : ℕ}

abbrev Key (T : PlaceTower) (p : Nat.Primes) (n : ℕ) :=
  AbovePrime (T.K n) p

abbrev Key.pl (v : Key T p n) : Place (T.K n) := .finite v.1
abbrev Key.K (v : Key T p n) := v.pl.Comp
abbrev Key.read (v : Key T p n) : v.K →+* QpBar p := T.castComp _ v

theorem Key.norm_read (v : Key T p n) (x) : ‖v.read x‖ = ‖x‖ := by
  simpa using (T.isometry_castComp _ v).dist_eq x 0

abbrev Key.lower (w : Key T p n) (h : m ≤ n) : Key T p m :=
  ⟨w.val.restrict (T.incl h), (FinPlace.p_restrict _ _).trans w.property⟩

abbrev Key.up (w : Key T p n) (h : m ≤ n) :
    (w.lower h).K →+* w.K := Place.map (T.incl h) rfl

variable {s : Scale} {X Y Z W : Space s}

structure Parse (v : Key T p n) (M : Mat X Y (QpBar p)) (x : Mat X Y v.K) : Prop where
  tame : x.Tame
  maps : ∀ᶠ i in s.U, x.map v.read i = M i

namespace Parse

variable {v : Key T p n} {M N : Mat X Y (QpBar p)} {x y : Mat X Y v.K}

theorem bound (h : Parse v M x) {c} (p : M.AtMost c) : x.AtMost c :=
  (Mat.atMost_iso _ v.norm_read ..).mp (p.congr (h.maps.mono fun _ => Eq.symm))

theorem congr (h : Parse v M x) (e : ∀ᶠ i in s.U, M i = N i) : Parse v N x :=
  ⟨h.tame, (h.maps.and e).mono fun _ u => u.1.trans u.2⟩

theorem uniq (h : Parse v M x) (k : Parse v M y) : ∀ᶠ i in s.U, x i = y i := by
  filter_upwards [h.maps, k.maps] with i a b
  rw [← b] at a
  exact Matrix.ext fun j l => v.read.injective (congrArg (fun z => z j l) a)

theorem add (h : Parse v M x) (k : Parse v N y) : Parse v (M+N) (x+y) :=
  ⟨Mat.tame_admission.add h.tame k.tame, by
    rw [Mat.map_add]
    exact (h.maps.and k.maps).mono fun _ e => congrArg₂ (· + ·) e.1 e.2⟩

theorem seq {N : Mat Y Z (QpBar p)} {z} (h : Parse v M x) (k : Parse v N z) :
    Parse v (M.seq N) (x.seq z) :=
  ⟨Mat.tame_admission.seq h.tame k.tame, by
    rw [Mat.map_seq]
    exact (h.maps.and k.maps).mono fun _ e => congrArg₂ (· * ·) e.2 e.1⟩

theorem tensor {N : Mat Z W (QpBar p)} {z} (h : Parse v M x) (k : Parse v N z) :
    Parse v (M.tensor N) (x.tensor z) :=
  ⟨Mat.tame_admission.tensor h.tame k.tame, by
    rw [Mat.map_tensor]
    filter_upwards [h.maps, k.maps] with i a b
    apply Matrix.ext
    intro j l
    rw [Mat.tensor_apply, Mat.tensor_apply, a, b]⟩

theorem ofFn (g : X.grade = Y.grade) (f : ∀ i, X.basis i → Y.basis i) :
    Parse v (.ofFn f) (.ofFn f) :=
  ⟨Mat.tame_admission.ofFn g f, by rw [Mat.map_ofFn]; exact .of_forall fun _ => rfl⟩

theorem up (h : m ≤ n) {z} (k : Parse (v.lower h) M z) :
    Parse v M (z.map (v.up h)) := by
  have hi : (z.map (v.up h)).map v.read = z.map (v.lower h).read :=
    Mat.ext fun _ _ _ => T.compat_comp h (v := v.lower h) (w := v) rfl _
  exact ⟨(Mat.tame_iso _ (Place.norm_map (w := v.pl) (T.incl h) rfl) ..).mpr k.tame,
    hi.symm ▸ k.maps⟩

theorem exists_of_range (p : M.Tame)
    (h : ∀ᶠ i in s.U, ∀ y x, M i y x ∈ Set.range v.read) :
    ∃ z, Parse v M z := by
  let z := M.map (Function.invFun v.read)
  have e : ∀ᶠ i in s.U, z.map v.read i = M i := h.mono fun _ k =>
    Matrix.ext fun j l => Function.invFun_eq (k j l)
  exact ⟨z, (Mat.tame_iso _ v.norm_read ..).mp
    (Mat.tame_admission.congr p (e.mono fun _ => Eq.symm)), e⟩

theorem exists_stage (T : PlaceTower) (k : M.Small) :
    ∃ n, ∀ v : Key T p n, ∃ z, Parse v M z := by
  obtain ⟨E,h,inst⟩ := (k.fixed.and (stages_eventually_finite p)).exists
  obtain ⟨n,hn⟩ := (T.eventually_cover E).exists
  exact ⟨n, fun v => exists_of_range k.toTame (h.mono fun _ e y x => hn v (e y x))⟩

end Parse

variable {F : LField} (q : T.Path p)

theorem covers (T : PlaceTower) (F : LField) : ∃ n, F ≤ (T.K n).toLField := by
  obtain ⟨n,h⟩ := T.cofinal F.normal
  exact ⟨n, LField.normal_le.mp h⟩

abbrev pick (n) : Key T p n := q.place n

theorem pick_eq (h : F ≤ (T.K n).toLField) (x : F) :
    q.level n (LField.incl h x) = q.placeMap F x := by
  rw [← q.emb_emb, LField.emb_incl]
  rfl

theorem Parse.picked (h : F ≤ (T.K n).toLField)
    {M : Mat X Y F} (p : M.Admissible) :
    Parse (pick q n) (M.map (q.placeMap F))
      ((M.map (LField.incl h)).atPlace (pick q n).pl) :=
  ⟨(p.map _).tame _, .of_forall fun _ => Matrix.ext fun _ _ =>
    (T.castComp_algebraMap _ (pick q n) _).trans (pick_eq q h _)⟩

theorem picked_tame {M : Mat X Y F} (p : M.Admissible) :
    (M.map (q.placeMap F)).Tame := by
  obtain ⟨n,h⟩ := covers T F
  have k := Parse.picked q h p
  exact Mat.tame_admission.congr ((Mat.tame_iso _ (pick q n).norm_read ..).mpr k.tame) k.maps

theorem Parse.exists_picked (h : F ≤ (T.K n).toLField)
    {M : Mat X Y F} (hm : M.Admissible) (v : Key T p n) :
    ∃ z, Parse v (M.map (q.placeMap F)) z := by
  apply Parse.exists_of_range (picked_tame q hm)
  refine .of_forall fun i y x => ?_
  change q.placeMap F (M i y x) ∈ _
  rw [← pick_eq q h]
  exact T.mem_range_castComp _ v _ _

theorem picked_small {M : Mat X Y F} (hm : M.Admissible) :
    (M.map (q.placeMap F)).Small := by
  refine ⟨picked_tame q hm, ?_⟩
  let b := Module.finBasis ℚ F
  have h : ∀ᶠ E in stages p, ∀ i, q.placeMap F (b i) ∈ E :=
    eventually_all.mpr (fun _ => stages_eventually_mem ..)
  filter_upwards [h] with E hb
  have H (x : F) : q.placeMap F x ∈ E := by
    rw [← b.sum_repr x, map_sum]
    apply sum_mem
    intro i _
    rw [Rat.smul_def, map_mul, map_ratCast]
    exact E.mul_mem (by rw [← map_ratCast (algebraMap ℚ_[p.val] (QpBar p))]; exact E.algebraMap_mem _) (hb i)
  exact .of_forall fun i y x => H (M i y x)

end PrimeAct
end OAI.NumberTheory.Langlands.OC
