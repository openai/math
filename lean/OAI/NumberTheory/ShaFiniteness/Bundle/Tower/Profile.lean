module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Shift

/-! Closed admissible subgroups are the same as compatible cut systems. -/

@[expose] public section
noncomputable section
open Filter
namespace OAI.NumberTheory.ShaFiniteness.Tower
open Stage Stage.Obj

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {L K R : T.Lat} {a b c d : ℝ}

namespace Lat

theorem ev_down_le (L K : T.Lat) : ∀ᶠ s in atTop, L.down s ≤ K := by
  obtain ⟨a, ha⟩ : ∃ a, L ≤ T.tail a := L.upper
  obtain ⟨b, hb⟩ : ∃ b, T.tail b ≤ K := K.lower
  filter_upwards [eventually_ge_atTop (b-a)] with s hs
  refine (down_mono s ha).trans ?_
  beta_reduce
  rw [tail_down]
  exact (tail_anti (by linarith : b ≤ a+s)).trans hb

theorem ev_le_down (L K : T.Lat) : ∀ᶠ s in atBot, L ≤ K.down s := by
  obtain ⟨a, h⟩ := (ev_down_le L K).exists
  filter_upwards [eventually_le_atBot (-a)] with s hs
  exact le_trans (by simpa [down_down] using down_mono (-a) h) (K.down_anti hs)

theorem ev_mem_down (L : T.Lat) (x : T) : ∀ᶠ s in atBot, x ∈ L.down s :=
  let ⟨a, h⟩ := T.cover x
  ((T.tail a).ev_le_down L).mono fun _ k => k h

theorem sep_down (L : T.Lat) {x : T} (h : ∀ b, x ∈ L.down b) : x = 0 :=
  T.sep x fun a => let ⟨b, hb⟩ := (L.ev_down_le (T.tail a)).exists; hb (h b)

end Lat

/-- Admissible closed subgroup (common part of `Sub` and `Lat`). -/
structure Rigid (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  closed (x) : (∀ a, ∃ y ∈ sg, x-y ∈ T.suf a) → x ∈ sg

def Sub.rigid (U : T.Sub) : T.Rigid :=
  ⟨_, U.adm, U.closed⟩

def Lat.rigid (L : T.Lat) : T.Rigid :=
  ⟨_, L.adm, fun x h => by
    obtain ⟨a, ha⟩ := L.lower
    obtain ⟨y, hy, ex⟩ := h a
    simpa using L.sg.add_mem (ha ex) hy⟩

namespace Rigid

variable {U V : T.Rigid}

theorem sg_injective : Function.Injective (sg : T.Rigid → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

def cut (U : T.Rigid) (L K : T.Lat) : (L.window K).Cut :=
  (U.adm.isCut L K).cut

theorem mem_cut {z} :
    z ∈ U.cut L K ↔ ∃ x : L.sg, x.val ∈ U.sg ∧ L.cls K x = z := .rfl

theorem cls_mem (x : L.sg) (hx : x.val ∈ U.sg) :
    L.cls K x ∈ U.cut L K := mem_cut.mpr ⟨_, hx, rfl⟩

theorem cut_mono (h : U.sg ≤ V.sg) (L K : T.Lat) :
    U.cut L K ≤ V.cut L K := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
  exact cls_mem _ (h hx)

theorem mem_of_cuts (x : L.sg) (R : T.Lat)
    (h : ∀ᶠ b in atTop, L.cls (R.down b) x ∈ U.cut L (R.down b)) :
    x.val ∈ U.sg := by
  refine U.closed _ fun a => ?_
  obtain ⟨b, hb, k⟩ := (h.and (R.ev_down_le (T.tail a))).exists
  obtain ⟨y, hy, e⟩ := mem_cut.mp hb
  exact ⟨_, hy, k ((L.cls_eq_cls ..).mp e.symm)⟩

theorem le_of_cuts (R : T.Lat) (h : ∀ a b,
    U.cut (R.down a) (R.down b) ≤ V.cut (R.down a) (R.down b)) :
    U.sg ≤ V.sg := by
  intro x hx
  obtain ⟨a, ha⟩ := (R.ev_mem_down x).exists
  exact mem_of_cuts ⟨x, ha⟩ R (Eventually.of_forall fun b => h a b (cls_mem _ hx))

theorem cut_right (U : T.Rigid) (h : K ≤ R) :
    (Lat.trim (le_refl L) h).map (U.cut L K) = U.cut L R := by
  ext z
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_cut.mp hw
    rw [Lat.trim_cls]
    exact cls_mem _ hx
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_cut.mp hz
    exact ⟨_, cls_mem x hx, Lat.trim_cls ..⟩

theorem cut_left' (U : T.Rigid) (hle : K ≤ L ∨ L ≤ K) (h : L ≤ R) :
    (Lat.trim h (le_refl K)).comap (U.cut R K) = U.cut L K := by
  ext z
  obtain ⟨x, rfl⟩ := L.cls_surj K z
  rcases hle with k|k
  · rw [Obj.Hom.mem_comap, Lat.trim_cls]
    constructor
    · intro hz
      obtain ⟨y, hy, e⟩ := mem_cut.mp hz
      have d : y.val - x.val ∈ K := (R.cls_eq_cls ..).mp e
      have yl : y.val ∈ L := by simpa using L.add_mem (k d) x.property
      exact mem_cut.mpr ⟨⟨_, yl⟩, hy, (L.cls_eq_cls ..).mpr d⟩
    · intro hz
      obtain ⟨y, hy, e⟩ := mem_cut.mp hz
      exact mem_cut.mpr ⟨⟨_, h y.property⟩, hy, (R.cls_eq_cls ..).mpr ((L.cls_eq_cls ..).mp e)⟩
  · rw [(L.cls_eq_zero ..).mpr (k x.property)]
    exact iff_of_true (Cut.zero_mem _) (Cut.zero_mem _)

theorem cut_left (U : T.Rigid) (hle : K ≤ L) (h : L ≤ R) :
    (Lat.trim h (le_refl K)).comap (U.cut R K) = U.cut L K :=
  U.cut_left' (.inl hle) h

end Rigid

theorem Lat.complete_of_small {K : ℕ → T.Lat} (h : Antitone K)
    (hs : ∀ n, K n ≤ T.tail n) (x : ℕ → T)
    (hx : ∀ n, x (n+1) - x n ∈ K n) :
    ∃ y, ∀ n, y - x n ∈ K n := by
  obtain ⟨y, hy⟩ := T.complete x fun n => hs n (hx n)
  refine ⟨y, fun n => ?_⟩
  have approx (m : ℕ) (hm : n ≤ m) : x m - x n ∈ K n := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih => simpa using (K n).add_mem (h hm (hx m)) ih
  obtain ⟨d, hd⟩ := (K n).lower
  let m := max n ⌈d⌉₊
  have dm : d ≤ m := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right n ⌈d⌉₊)
  have i : y - x m ∈ K n := hd (T.anti dm (hy m))
  simpa using (K n).add_mem i (approx m (le_max_left ..))

structure Profile (R : T.Lat) where
  C (a b : ℝ) : ((R.down a).window (R.down b)).Cut
  right (a : ℝ) {b d : ℝ} (h : d ≤ b) :
    (Lat.trim le_rfl (R.down_anti h)).map (C a b) = C a d
  left {a c : ℝ} (h : c ≤ a) (b : ℝ) :
    (Lat.trim (R.down_anti h) le_rfl).comap (C c b) = C a b

def Rigid.profile (U : T.Rigid) (R : T.Lat) : Profile R where
  C _ _ := U.cut _ _
  right _ _ _ h := U.cut_right (R.down_anti h)
  left {a _} h b := U.cut_left' ((le_total a b).imp (fun h => R.down_anti h) (fun h => R.down_anti h)) (R.down_anti h)

namespace Profile

variable (P : Profile R)

def Good (x : T) : Prop :=
  ∀ a (hx : x ∈ R.down a), ∀ b, (R.down a).cls (R.down b) ⟨x, hx⟩ ∈ P.C a b

theorem agree (x : T) (ha : x ∈ R.down a) (hc : x ∈ R.down c) (b : ℝ) :
    (R.down a).cls (R.down b) ⟨x, ha⟩ ∈ P.C a b ↔
    (R.down c).cls (R.down b) ⟨x, hc⟩ ∈ P.C c b := by
  rcases le_total a c with h|h <;> rw [← P.left h, Obj.Hom.mem_comap, Lat.trim_cls]

theorem good_of_one (x : T) (hx : x ∈ R.down a)
    (h : ∀ b, (R.down a).cls (R.down b) ⟨x, hx⟩ ∈ P.C a b) : P.Good x :=
  fun _ k b => (P.agree x hx k b).mp (h b)

def sg : AddSubgroup T where
  carrier := Set.ofPred P.Good
  zero_mem' a _ b := show (R.down a).cls (R.down b) 0 ∈ _ from by simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, k⟩ := ((R.ev_mem_down x).and (R.ev_mem_down y)).exists
    apply P.good_of_one _ ((R.down a).add_mem ha k)
    intro b
    change (R.down a).cls (R.down b) ((⟨x, ha⟩ : (R.down a).sg) + ⟨y, k⟩) ∈ _
    rw [map_add]
    exact Cut.add_mem _ (hx _ ha b) (hy _ k b)
  neg_mem' := by
    intro x hx
    obtain ⟨a, ha⟩ := (R.ev_mem_down x).exists
    apply P.good_of_one _ ((R.down a).neg_mem ha)
    intro b
    change (R.down a).cls (R.down b) (- (⟨x, ha⟩ : (R.down a).sg)) ∈ _
    rw [map_neg]
    exact Cut.neg_mem _ (hx _ ha b)

private theorem seq {X : ℕ → Type*} (r : ∀ n, X n → X (n+1) → Prop)
    (h : ∀ n x, ∃ y, r n x y) (x : X 0) :
    ∃ z : ∀ n, X n, z 0 = x ∧ ∀ n, r n (z n) (z (n+1)) := by
  choose f hf using h
  exact ⟨Nat.rec x f, rfl, fun _ => hf _ _⟩

theorem lift {z} (hz : z ∈ P.C a b) :
    ∃ x : (R.down a).sg, P.Good x ∧ (R.down a).cls (R.down b) x = z := by
  obtain ⟨s, hsa, hsb, hsmall⟩ := ((eventually_ge_atTop a).and
    ((eventually_ge_atTop b).and (R.ev_down_le (T.tail 0)))).exists
  let t (n : ℕ) := s+n
  let K (n : ℕ) := R.down (t n)
  have tm : Monotone t := fun _ _ h => add_le_add_right (by exact_mod_cast h) _
  have k (n) : K n ≤ T.tail n := by
    simpa [K, t, Lat.down_down, Lat.tail_down] using Lat.down_mono (n:ℝ) hsmall
  let L := R.down a
  have link (n : ℕ) (d : ℝ) (h : d ≤ t n) {w} (hw : w ∈ P.C a d) :
      ∃ y : { y : L.sg // L.cls (K n) y ∈ P.C a (t n) }, L.cls (R.down d) y.val = w := by
    rw [← P.right a h, Obj.Hom.mem_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨y, rfl⟩ := L.cls_surj _ v
    exact ⟨⟨y, hv⟩, (Lat.trim_cls le_rfl (R.down_anti h) y).symm⟩
  obtain ⟨x, hx⟩ := link 0 b (by simpa [t]) hz
  let X (n : ℕ) := { y : L.sg // L.cls (K n) y ∈ P.C a (t n) }

  obtain ⟨p, p0, step⟩ := seq (fun n (u : X n) (v : X (n+1)) =>
      L.cls (K n) v.val = L.cls (K n) u.val)
    (fun n u => link (n+1) _ (tm n.le_succ) u.property) x
  obtain ⟨y, hy⟩ := Lat.complete_of_small (R.down_anti.comp_monotone tm) k
    (fun n => (p n).val.val) (fun n => (L.cls_eq_cls ..).mp (step n))
  have yl : y ∈ L := by
    have h := R.down_anti (show a ≤ t 0 by simpa [t]) (hy 0)
    simpa using L.add_mem h (p 0).val.property
  refine ⟨⟨_, yl⟩, P.good_of_one _ yl (fun d => ?_), ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (d-s)
    have he : L.cls (K n) ⟨_, yl⟩ ∈ P.C a (t n) := by
      rw [(L.cls_eq_cls _ _ (p n).val).mpr (hy n)]
      exact (p n).property
    rw [← P.right a (by dsimp [t]; linarith : d ≤ t n), Obj.Hom.mem_map]
    exact ⟨_, he, Lat.trim_cls ..⟩
  · rw [← hx, ← p0]
    exact (L.cls_eq_cls ..).mpr (R.down_anti (show b ≤ t 0 by simpa [t]) (hy 0))

theorem adm : T.Adm P.Good := by
  intro c d
  let L := T.tail c
  let K := T.tail d
  obtain ⟨a, ha⟩ := (L.ev_le_down R).exists
  obtain ⟨b, hb, hb'⟩ := ((R.ev_down_le L).and (R.ev_down_le K)).exists
  let U := (Lat.trim ha (le_refl (R.down b))).comap (P.C a b)
  let f := T.tailIso c d
  let g := f.hom.comp (Lat.trim (le_refl L) hb')
  have e (x : L.sg) : g (L.cls (R.down b) x) = T.see c d x := by
    rw [show g = _ from rfl, Obj.Hom.comp_apply, Lat.trim_cls]
    exact T.tailIso_cls _ _ x
  refine (g.map U).isCut.congr fun z => ?_
  rw [Obj.Hom.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ := L.cls_surj _ v
    rw [show U = _ from rfl, Obj.Hom.mem_comap, Lat.trim_cls] at hv
    obtain ⟨y, hy, eq⟩ := P.lift hv
    have dxy : y.val - x.val ∈ R.down b := ((R.down a).cls_eq_cls ..).mp eq
    have yl : y.val ∈ L := by simpa using L.add_mem (hb dxy) x.property
    rw [e]
    exact ⟨⟨_, yl⟩, hy, (T.see_eq_see ..).mpr (hb' dxy)⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ?_, e x⟩
    erw [show U = _ from rfl, Obj.Hom.mem_comap, Lat.trim_cls]
    exact hx _ _ _

def realize : T.Rigid where
  sg := P.sg
  adm := P.adm
  closed x h a ha b := by
    obtain ⟨d, hd⟩ := (R.down a ⊓ R.down b).lower
    obtain ⟨y, hy, k⟩ := h d
    have yl : y ∈ R.down a := by simpa using (R.down a).sub_mem ha (hd k).1
    rw [((R.down a).cls_eq_cls _ _ ⟨_, yl⟩).mpr (hd k).2]
    exact hy _ _ _

@[simp] theorem realize_cut (a b : ℝ) :
    P.realize.cut (R.down a) (R.down b) = P.C a b := by
  ext z
  rw [Rigid.mem_cut]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx _ _ _, P.lift⟩

end Profile

end OAI.NumberTheory.ShaFiniteness.Tower
