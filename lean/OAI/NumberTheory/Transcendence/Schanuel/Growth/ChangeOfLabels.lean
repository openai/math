module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Entropy
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice

/-!
# Action of quasi-additive equivalences on limit states
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.Analysis.Scale

open OAI.NumberTheory.Transcendence.Schanuel
open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {s : Scale ι}
variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*} {W : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]

variable {e : ∀ i, X i ≃ Y i}

/-- Alias to `QuasiAdditive` for equivalences. -/
abbrev QuasiAdditiveEquiv (s : Scale ι) (e : ∀ i, X i ≃ Y i) : Prop :=
  s.QuasiAdditive (fun i p => e i p)

namespace QuasiAdditiveEquiv

theorem quasi (he : s.QuasiAdditiveEquiv e) : s.QuasiAdditive (fun i p => e i p) := he

theorem refl : s.QuasiAdditiveEquiv (fun i => Equiv.refl (X i)) := QuasiAdditive.id

theorem symm (he : s.QuasiAdditiveEquiv e) : s.QuasiAdditiveEquiv (fun i => (e i).symm) :=
  he.quasi.symm

theorem trans (he : s.QuasiAdditiveEquiv e) {d : ∀ i, Y i ≃ Z i} (hd : s.QuasiAdditiveEquiv d) :
    s.QuasiAdditiveEquiv (fun i => (e i).trans (d i)) :=
  hd.quasi.comp he.quasi

theorem prod (he : s.QuasiAdditiveEquiv e) {d : ∀ i, Z i ≃ W i} (hd : s.QuasiAdditiveEquiv d) :
    s.QuasiAdditiveEquiv (fun i => (e i).prodCongr (d i)) :=
  he.quasi.prod hd.quasi

theorem addEquiv (e : ∀ i, X i ≃+ Y i) : s.QuasiAdditiveEquiv (fun i => (e i).toEquiv) :=
  QuasiAdditive.addEquiv e

theorem swap : s.QuasiAdditiveEquiv (fun i => Equiv.prodComm (X i) (Y i)) :=
  QuasiAdditive.of_additive fun _ _ _ => rfl

theorem assoc : s.QuasiAdditiveEquiv (fun i => Equiv.prodAssoc (X i) (Y i) (Z i)) :=
  QuasiAdditive.of_additive fun _ _ _ => rfl

theorem sign : s.QuasiAdditiveEquiv (fun i => Equiv.neg (X i)) := QuasiAdditive.id.neg

end QuasiAdditiveEquiv

variable {U V : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
variable {f : ∀ i, U i → V i}

theorem QuasiAdditive.shear (hf : s.QuasiAdditive f) : s.QuasiAdditiveEquiv (fun i => shear (f i)) :=
  QuasiAdditive.fst.pair (QuasiAdditive.snd.sub (hf.comp .fst))

theorem QuasiAdditive.mix (hf : s.QuasiAdditive f) : s.QuasiAdditiveEquiv (fun i => mixQuot (f i)) :=
  (hf.row .id).pair .fst
end OAI.Analysis.Scale

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

variable {e : ∀ i, X i ≃ Y i}

namespace StateFamily

theorem Represents.map {f : ∀ i, X i → Y i} {x : StateFamily B X} {y : StateFamily B Y}
    {a : LimitState B X} {b : LimitState B Y} (hx : x.Represents a) (hy : y.Represents b) (hf : B.QuasiAdditive f)
    (h : defect f x y = 0) : LimitState.Map f a b :=
  ⟨hf, (hx.defect_eq hy hf).symm.trans h⟩

end StateFamily

namespace LimitState

private theorem exists_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    ∃ b : LimitState B Y, Map (fun i p => e i p) a b ∧ Map (fun i p => (e i).symm p) b a := by
  obtain ⟨l, u, hc⟩ := a.live_rep.bounded
  obtain ⟨hy, h, k⟩ := a.live_rep.transit hc he.quasi
  exact ⟨_, a.represents.map hy.represents he.quasi h, hy.represents.map a.represents he.symm.quasi k⟩

open Classical in
/-- Relabel action via an equivalence (assumed quasi-additive in API). -/
def relabel (e : ∀ i, X i ≃ Y i) (a : LimitState B X) : LimitState B Y :=
  if he : B.QuasiAdditiveEquiv e then (exists_relabel he a).choose else anchor B Y 0

theorem map_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    Map (fun i p => e i p) a (relabel e a) := by
  rw [relabel, dite_eq_left he]
  exact (exists_relabel he a).choose_spec.1

theorem map_relabel_symm (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    Map (fun i p => (e i).symm p) (relabel e a) a := by
  rw [relabel, dite_eq_left he]
  exact (exists_relabel he a).choose_spec.2

variable {a a' : LimitState B X} {b : LimitState B Y} {c : LimitState B Z}

theorem le_relabel (he : B.QuasiAdditiveEquiv e) :
    b ≤ relabel e a ↔ Map (fun i p => e i p) a b :=
  ⟨fun h => (map_relabel he a).anti_right h,
    fun h => le_of_map_id ((h.comp (map_relabel_symm he a)).congr
      fun i => (e i).apply_symm_apply)⟩

theorem relabel_le (he : B.QuasiAdditiveEquiv e) :
    relabel e a ≤ b ↔ Map (fun i p => (e i).symm p) b a :=
  ⟨fun h => (map_relabel_symm he a).mono_left h,
    fun h => le_of_map_id (((map_relabel he a).comp h).congr
      fun i => (e i).apply_symm_apply)⟩

theorem relabel_eq_iff (he : B.QuasiAdditiveEquiv e) :
    relabel e a = b ↔ Map (fun i p => e i p) a b ∧ Map (fun i p => (e i).symm p) b a := by
  rw [le_antisymm_iff, and_comm, le_relabel he, relabel_le he]

theorem reciprocity (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => e i p) a b - length b =
      defect (fun i p => (e i).symm p) b a - length a :=
  StateFamily.reciprocity he.quasi a.live_rep.bounded b.live_rep.bounded

theorem length_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    length (relabel e a) = length a := by
  have h := reciprocity he a (relabel e a)
  rw [(map_relabel he a).vanishes, (map_relabel_symm he a).vanishes] at h
  exact sub_right_inj.mp h

theorem relabel_eq_of_length (he : B.QuasiAdditiveEquiv e)
    (h : Map (fun i p => e i p) a b) (h' : length a ≤ length b) :
    relabel e a = b :=
  (eq_of_length_le ((le_relabel he).mpr h) ((length_relabel he a).le.trans h')).symm

theorem map_from_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Y i → Z i} :
    Map f (relabel e a) c ↔ Map (fun i p => f i (e i p)) a c :=
  ⟨fun h => h.comp (map_relabel he a), fun h =>
    (h.comp (map_relabel_symm he a)).congr fun _ _ => congrArg _ (Equiv.apply_symm_apply ..)⟩

theorem map_to_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Z i → Y i} :
    Map f c (relabel e a) ↔ Map (fun i p => (e i).symm (f i p)) c a :=
  ⟨fun h => (map_relabel_symm he a).comp h, fun h =>
    ((map_relabel he a).comp h).congr fun _ _ => Equiv.apply_symm_apply ..⟩

theorem defect_from_relabel (he : B.QuasiAdditiveEquiv e) {f : ∀ i, Y i → Z i} (hf : B.QuasiAdditive f)
    (a : LimitState B X) (c : LimitState B Z) :
    defect f (relabel e a) c = defect (fun i p => f i (e i p)) a c := by
  apply le_antisymm _ ((map_relabel he a).defect_comp_le hf c)
  simpa using (map_relabel_symm he a).defect_comp_le (hf.comp he.quasi) c

theorem defect_to_relabel (he : B.QuasiAdditiveEquiv e) (f : ∀ i, Z i → Y i)
    (c : LimitState B Z) (a : LimitState B X) :
    defect f c (relabel e a) = defect (fun i p => (e i).symm (f i p)) c a := by
  apply le_antisymm _ ((map_relabel_symm he a).defect_precomp_le f c)
  simpa using (map_relabel he a).defect_precomp_le (fun i p => (e i).symm (f i p)) c

theorem defect_via_relabel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (b : LimitState B Y) :
    defect (fun i p => e i p) a b = D b (relabel e a) :=
  (defect_from_relabel he .id a b).symm

theorem D_relabel (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    D (relabel e a) (relabel e a') = D a a' := by
  rw [← defect_via_relabel he, defect_to_relabel he]
  simp only [Equiv.symm_apply_apply]; rfl

theorem relabel_le_relabel (he : B.QuasiAdditiveEquiv e) :
    relabel e a ≤ relabel e a' ↔ a ≤ a' := by
  rw [le_def, D_relabel he, ← le_def]

theorem relabel_mono (he : B.QuasiAdditiveEquiv e) (h : a ≤ a') : relabel e a ≤ relabel e a' :=
  (relabel_le_relabel he).mpr h

theorem relabel_anchor (he : B.QuasiAdditiveEquiv e) (t : ℝ) :
    relabel e (anchor B X t) = anchor B Y t :=
  (relabel_eq_iff he).mpr ⟨map_anchor he.quasi t, map_anchor he.symm.quasi t⟩

theorem Band.relabel {l u : ℝ} (h : Band l u a) (he : B.QuasiAdditiveEquiv e) :
    Band l u (relabel e a) :=
  ⟨h.ordered,
    by rw [← relabel_anchor he]; exact relabel_mono he h.lower,
    by rw [← relabel_anchor he]; exact relabel_mono he h.upper⟩

theorem relabel_symm_cancel (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) :
    relabel (fun i => (e i).symm) (relabel e a) = a :=
  (relabel_eq_iff he.symm).mpr ⟨map_relabel_symm he a, map_relabel he a⟩

theorem relabel_symm_cancel' (he : B.QuasiAdditiveEquiv e) (b : LimitState B Y) :
    relabel e (relabel (fun i => (e i).symm) b) = b :=
  relabel_symm_cancel he.symm b

@[simp] theorem relabel_refl (a : LimitState B X) :
    relabel (fun _ => Equiv.refl _) a = a :=
  (relabel_eq_iff .refl).mpr ⟨map_self a, map_self a⟩

theorem relabel_trans {d : ∀ i, Y i ≃ Z i} (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d) (a : LimitState B X) :
    relabel (fun i => (e i).trans (d i)) a = relabel d (relabel e a) :=
  (relabel_eq_iff (he.trans hd)).mpr
    ⟨(map_relabel hd _).comp (map_relabel he _),
      (map_relabel_symm he _).comp (map_relabel_symm hd _)⟩

theorem relabel_near {d : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e)
    (h : B.Near (fun i p => e i p) (fun i p => d i p)) (a : LimitState B X) :
    relabel e a = relabel d a := by
  have hd : B.QuasiAdditiveEquiv d := h.quasi he.quasi
  exact relabel_eq_of_length he ((map_relabel hd a).of_near h.symm) (length_relabel hd a).ge

theorem relabel_prod {d : ∀ i, Z i ≃ W i} (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (a : LimitState B X) (c : LimitState B Z) :
    relabel (fun i => (e i).prodCongr (d i)) (pack a c) =
      pack (relabel e a) (relabel d c) :=
  (relabel_eq_iff (he.prod hd)).mpr
    ⟨(map_relabel he _).prod (map_relabel hd _),
      (map_relabel_symm he _).prod (map_relabel_symm hd _)⟩

theorem relabel_shift (he : B.QuasiAdditiveEquiv e) (a : LimitState B X) (s : ℝ) :
    relabel e (shift a s) = shift (relabel e a) s :=
  (relabel_eq_iff he).mpr ⟨(map_relabel he _).shift s, (map_relabel_symm he _).shift s⟩

theorem relabel_geo (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) (t : I) :
    relabel e (geo a a' t) = geo (relabel e a) (relabel e a') t :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).geo (map_relabel he _) t,
      (map_relabel_symm he _).geo (map_relabel_symm he _) t⟩

theorem relabel_inf (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    relabel e (a ⊓ a') = relabel e a ⊓ relabel e a' :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).inf (map_relabel he _),
      (map_relabel_symm he _).inf (map_relabel_symm he _)⟩

theorem relabel_sup (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    relabel e (a ⊔ a') = relabel e a ⊔ relabel e a' :=
  (relabel_eq_iff he).mpr
    ⟨(map_relabel he _).sup (map_relabel he _),
      (map_relabel_symm he _).sup (map_relabel_symm he _)⟩

theorem relabel_clip (he : B.QuasiAdditiveEquiv e) (l u : ℝ) (a : LimitState B X) :
    relabel e (clip l u a) = clip l u (relabel e a) :=
  (relabel_eq_iff he).mpr ⟨(map_relabel he _).clip _ _, (map_relabel_symm he _).clip _ _⟩

/-- The relabel action as order isomorphism. -/
@[expose] def relabelIso (he : B.QuasiAdditiveEquiv e) : LimitState B X ≃o LimitState B Y where
  toFun := relabel e
  invFun := relabel (fun i => (e i).symm)
  left_inv := relabel_symm_cancel he
  right_inv := relabel_symm_cancel' he
  map_rel_iff' := relabel_le_relabel he

end LimitState

namespace StateFamily

variable {x : StateFamily B X} {a : LimitState B X}

theorem Represents.transit {l u : ℝ} (hx : x.Represents a) (hc : Caps l u x) (he : B.QuasiAdditiveEquiv e) :
    (forward (fun i p => e i p) u x).Represents (a.relabel e) := by
  obtain ⟨hy, h, k⟩ := hx.live.transit hc he.quasi
  exact ⟨hy, ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map hy.represents he.quasi h, hy.represents.map hx he.symm.quasi k⟩).symm⟩

theorem Represents.move (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : (run e x).Bounded) :
    (run e x).Represents (a.relabel e) := by
  obtain ⟨hy, h, k⟩ := hx.live.move he.quasi hy
  exact ⟨hy, ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map hy.represents he.quasi h, hy.represents.map hx he.symm.quasi k⟩).symm⟩

theorem Represents.run (hx : x.Represents a) (e : ∀ i, X i ≃+ Y i) :
    (run (fun i => (e i).toEquiv) x).Represents (a.relabel (fun i => (e i).toEquiv)) :=
  hx.move (.addEquiv e) (hx.live.bounded.run e)

end StateFamily

namespace LimitState

@[simp] theorem relabel_swap (a : LimitState B X) (b : LimitState B Y) :
    relabel (fun _ => Equiv.prodComm ..) (pack a b) = pack b a :=
  ((a.represents.pack b.represents).run (fun _ => AddEquiv.prodComm)).unique (b.represents.pack a.represents)
    (funext fun i => Circuit.run_swap (a.rep i) (b.rep i))

@[simp] theorem relabel_assoc (a : LimitState B X) (b : LimitState B Y) (c : LimitState B Z) :
    relabel (fun _ => Equiv.prodAssoc ..) (pack (pack a b) c) = pack a (pack b c) :=
  (((a.represents.pack b.represents).pack c.represents).run (fun _ => AddEquiv.prodAssoc)).unique
    (a.represents.pack (b.represents.pack c.represents))
    (funext fun i => Circuit.run_assoc (a.rep i) (b.rep i) (c.rep i))

@[simp] theorem relabel_neg (a : LimitState B X) : relabel (fun _ => Equiv.neg _) a = a :=
  relabel_eq_of_length .sign (map_neg_self a) le_rfl

variable {f : ∀ i, X i → Y i} {a : LimitState B X} {b : LimitState B Y}

theorem Map.shear (hf : Map f a b) :
    relabel (fun i => shear (f i)) (pack a b) = pack a b :=
  relabel_eq_of_length hf.quasi.shear
    ((map_fst a b).pair ((map_snd a b).sub (hf.comp (map_fst a b)))) le_rfl

theorem D_shear (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    D (pack a b) (relabel (fun i => shear (f i)) (pack a b)) = defect f a b := by
  rw [← defect_via_relabel hf.shear]
  apply le_antisymm
  · refine (defect_col (map_fst a b).quasi (Scale.QuasiAdditive.snd.sub (hf.comp .fst))
      (pack a b) a b).trans ?_
    rw [(map_fst a b).vanishes, zero_add]
    simp only [sub_eq_add_neg]
    refine (defect_add _ _ _ _).trans ?_
    rw [(map_snd a b).vanishes, zero_add, defect_neg]
    exact (map_fst a b).defect_comp_le hf b
  · refine le_trans ?_ ((map_inl a b).defect_comp_le hf.shear.quasi _)
    refine le_trans ?_ ((map_snd a b).defect_precomp_le _ _)
    simp

theorem map_iff_shear (hf : B.QuasiAdditive f) :
    Map f a b ↔ relabel (fun i => shear (f i)) (pack a b) = pack a b :=
  ⟨Map.shear, fun h => ⟨hf, by rw [← D_shear hf, h, D_self]⟩⟩

end LimitState
