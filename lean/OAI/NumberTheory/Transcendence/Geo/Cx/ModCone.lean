module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc

/-!
# Derived reduction modulo an integer

`Hom.ModCone n g` says g exhibits its target as the reduction of
its source modulo n (using the cone model). We require g killed by n
on the nose.

We include a dévissage result lifting such a comparison modulo p to
modulo p-powers, for targets with flat cohomology in a single degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

open Function

variable {X : Cx} {Y : Cx} {Z : Cx} {m n p : ℕ} {i j : ℤ}

abbrev modCone (X : Cx) (n : ℕ) := cone (n • Hom.id X)

namespace Hom

lemma comp_nsmul (n : ℕ) (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) : g.comp (n • f) = n • g.comp f := by
  ext; simp

lemma nsmul_comp (n : ℕ) (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) : (n • g).comp f = n • g.comp f := by
  ext; simp

lemma nsmul_H (n : ℕ) (f : X ⟶ₖ Y) (i : ℤ) : (n • f).H i = n • f.H i := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih]

attribute [local simp] comp_nsmul nsmul_comp
def modMap (f : X ⟶ₖ Y) (n : ℕ) : X.modCone n ⟶ₖ Y.modCone n :=
  cone.map f f (by simp)

lemma Qiso.modMap {f : X ⟶ₖ Y} (hf : f.Qiso) (n : ℕ) : (f.modMap n).Qiso :=
  cone.qiso_map _ hf hf

def modDesc (f : X ⟶ₖ Y) (n : ℕ) (h : n • f = 0) : X.modCone n ⟶ₖ Y :=
  cone.desc f (.ofEq (by simp [h]))

lemma modDesc_f_apply (f : X ⟶ₖ Y) (n : ℕ) (h : n • f = 0) (z : (X.modCone n).E i) :
    (f.modDesc n h).f i z = f.f i (cone.fst z) := by simp [modDesc]

/-- f exhibits its target as reduction modulo n of its source. -/
structure ModCone (n : ℕ) (f : X ⟶ₖ Y) : Prop where
  zero : n • f = 0
  qiso : (f.modDesc n zero).Qiso

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

lemma modDesc_comp_modMap (hg : n • g = 0) (f : X ⟶ₖ Y) :
    (g.modDesc n hg).comp (f.modMap n) =
      (g.comp f).modDesc n (by rw [← nsmul_comp, hg, zero_comp]) := by
  ext; simp [modDesc_f_apply, modMap]

lemma comp_modDesc (g : Y ⟶ₖ Z) (hf : n • f = 0) :
    g.comp (f.modDesc n hf) = (g.comp f).modDesc n (by rw [← comp_nsmul, hf, comp_zero]) := by
  ext; simp [modDesc_f_apply]

namespace ModCone

lemma pre (hg : g.ModCone n) (hf : (f.modMap n).Qiso) : (g.comp f).ModCone n where
  zero := by rw [← nsmul_comp, hg.zero, zero_comp]
  qiso := modDesc_comp_modMap hg.zero f ▸ hg.qiso.comp hf

lemma post (hf : f.ModCone n) (hg : g.Qiso) : (g.comp f).ModCone n where
  zero := by rw [← comp_nsmul, hf.zero, comp_zero]
  qiso := comp_modDesc g hf.zero ▸ hg.comp hf.qiso

lemma of_pre (h : (g.comp f).ModCone n) (hf : (f.modMap n).Qiso) (hg : n • g = 0) :
    g.ModCone n :=
  ⟨hg, hf.cancel_right (by rw [modDesc_comp_modMap]; exact h.qiso)⟩

lemma of_post (h : (g.comp f).ModCone n) (hg : g.Qiso) (hf : n • f = 0) :
    f.ModCone n :=
  ⟨hf, hg.cancel_left (by rw [comp_modDesc]; exact h.qiso)⟩

end ModCone
end Hom

lemma ShortExact.modCone {g : X ⟶ₖ Y} (s : ShortExact (n • Hom.id X) g) :
    g.ModCone n where
  zero := by simpa only [Hom.comp_nsmul, Hom.comp_id] using s.comp_eq_zero
  qiso := s.qiso_fromCone

attribute [local simp] Hom.nsmul_H

namespace modCone

abbrev ι (X : Cx) (n : ℕ) := cone.ι (n • Hom.id X)
abbrev δ (X : Cx) (n : ℕ) {i j : ℤ} (h : i+1=j) := cone.δ (n • Hom.id X) h

theorem les (X : Cx) (n : ℕ) :
    LES (fun i => n • AddMonoidHom.id (X.H i)) (ι X n).H (@δ X n) := by
  have h := cone.les (n • Hom.id X)
  have he : (n • Hom.id X).H = (fun i => n • AddMonoidHom.id (X.H i)) := by funext i; simp
  rwa [he] at h

theorem vanishing : Subsingleton ((X.modCone n).H i) ↔
    Surjective (fun x : X.H i => n • x) ∧ Injective (fun x : X.H (i+1) => n • x) :=
  let e := les X n
  ⟨fun h => ⟨surj_of_exact_zero (e.mid i) h, inj_of_exact_zero (e.left rfl) h⟩,
    fun h => zero_of_exact_surj_inj (e.mid i) (e.right rfl) (e.left rfl) h.1 h.2⟩

lemma vanishing_pow (h : Subsingleton ((X.modCone p).H i)) (n : ℕ) :
    Subsingleton ((X.modCone (p^n)).H i) := by
  rw [vanishing] at h ⊢
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    exact ⟨surjective_id, injective_id⟩
  | succ n ih =>
    simp only [pow_succ, mul_smul]
    exact ⟨ih.1.comp h.1, ih.2.comp h.2⟩

lemma modMap_bijective (n : ℕ) {f : X ⟶ₖ Y} (hf : Bijective (f.H i))
    (hf' : Bijective (f.H (i+1))) :
    Bijective ((f.modMap n).H i) := by
  let m := cone.maps (f := n • Hom.id X) (g := n • Hom.id Y) f f
    (by rw [Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id])
  let e := cone.les (n • Hom.id X)
  let e' := cone.les (n • Hom.id Y)
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_f i) (m.comm_g i) (m.comm_δ rfl) (m.comm_f _)
    (e.mid i) (e.right rfl) (e.left rfl) (e'.mid i) (e'.right rfl) (e'.left rfl)
    hf.2 hf hf' hf'.1

theorem qiso_trunc {b : ℤ} (h : (X.modCone n).IsHGE b) :
    ((X.truncGEKer b).π.modMap n).Qiso := by
  intro i
  rcases lt_or_ge i b with hi | hi
  · apply bijective_of_subsingletons _ (h _ hi)
    rw [vanishing]
    refine ⟨?_, ?_⟩
    · have : Subsingleton ((X.truncGE b).H i) := truncGE.isGE.H i hi
      intro x; exact ⟨x, this.elim ..⟩
    · rcases lt_or_ge (i+1) b with hj | hj
      · exact fun _ _ _ => (truncGE.isGE.H _ hj).elim ..
      intro x y e
      obtain ⟨x,rfl⟩ := truncGE.H_surjective _ x
      obtain ⟨y,rfl⟩ := truncGE.H_surjective _ y
      refine congrArg _ ((vanishing.mp (h _ hi)).2 ((truncGE.H_bijective hj).1 ?_))
      simpa only [map_nsmul] using e
  exact modMap_bijective n (truncGE.H_bijective hi) (truncGE.H_bijective (by omega))

end modCone

/-- If target is concentrated in degrees ≥ b, truncating the source
likewise does not hurt derived reduction. -/
lemma Hom.ModCone.truncGE {f : X ⟶ₖ Y} (h : f.ModCone n) {b : ℤ} (hb : Y.IsGE b) :
    (Cx.truncGE.desc f hb).ModCone n := by
  have ht : (X.modCone n).IsHGE b :=
    fun i hi => ⟨fun _ _ => (h.qiso i).1 ((hb.H i hi).elim ..)⟩
  apply of_pre _ (modCone.qiso_trunc ht)
  · ext i x
    obtain ⟨x,rfl⟩ := (X.truncGEKer b).π_surjective x
    simpa using congrArg (fun g => g.f i x) h.zero
  · rwa [Cx.truncGE.desc_π]

namespace modCone

lemma zero (z : (X.modCone n).H i) : n • z = 0 := by
  obtain ⟨z, hz, rfl⟩ := cl_surj z
  have hz' : (X.modCone n).Cycle (n • z) := by unfold Cycle; rw [map_nsmul, hz.d_zero, smul_zero]
  have e := (n • Hom.id _).H_cl hz
  simp at e
  rw [e, cl_eq_zero hz']
  refine ⟨cone.mk 0 (X.reindex (by omega) (cone.fst z)), ?_⟩
  ext <;> simp
  exact (eq_neg_of_add_eq_zero_right ((cone.cycle_iff _).mp hz).1).symm

variable {k : ℕ}

def reduce (X : Cx) (e : m = n*k) : X.modCone m ⟶ₖ X.modCone n :=
  cone.map (k • Hom.id X) (Hom.id X) (by simp [Hom.nsmul_comp, e, mul_smul])

lemma δ_reduce (e : m = n*k) (h : i+1=j) (z : (X.modCone m).H i) :
    δ X n h ((reduce X e).H i z) = k • δ X m h z := by
  rw [δ, reduce, cone.naturality]
  simp [δ]

lemma reduce_ι (e : m = n*k) (z : X.H i) :
    (reduce X e).H i ((ι X m).H i z) = (ι X n).H i z := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, reduce, cone.map_ι, Hom.comp_id]

lemma reduce_surjective (e : m = n*k) (hk : Subsingleton ((X.modCone k).H (i+1))) :
    Surjective ((reduce X e).H i) := by
  intro z
  obtain ⟨y,hy⟩ := (vanishing.mp hk).1 (δ X n rfl z)
  beta_reduce at hy
  have hy0 : m • y = 0 := by
    rw [e, mul_smul, hy]
    exact ((les X n).left rfl).apply_apply_eq_zero _
  obtain ⟨w,hw⟩ := ((les X m).left rfl y).mp hy0
  obtain ⟨x,hx⟩ := ((les X n).right rfl (z - (reduce X e).H i w)).mp
    (by rw [map_sub, δ_reduce, hw, hy, sub_self])
  exact ⟨(ι X m).H i x + w, by rw [map_add, reduce_ι, hx, sub_add_cancel]⟩

lemma reduce_eq_zero (e : m = n*k) (hn : Subsingleton ((X.modCone n).H (i+1)))
    (z : (X.modCone m).H i) :
    (reduce X e).H i z = 0 ↔ ∃ w, n • w = z := by
  refine ⟨fun hz => ?_, by rintro ⟨w,rfl⟩; rw [map_nsmul, zero]⟩
  obtain ⟨y,hy⟩ := (vanishing.mp hn).1 (δ X m rfl z)
  beta_reduce at hy
  have hy0 : m • y = 0 := by
    calc
      _ = k • n • y := by rw [← mul_smul, mul_comm k, ← e]
      _ = 0 := by rw [hy, ← δ_reduce e, hz, map_zero]
  obtain ⟨w,hw⟩ := ((les X m).left rfl y).mp hy0
  obtain ⟨x,hx⟩ := ((les X m).right rfl (z - n • w)).mp
    (by rw [map_sub, map_nsmul, hw, hy, sub_self])
  obtain ⟨v,hv⟩ := ((les X n).mid i x).mp
    (by rw [← reduce_ι e, hx, map_sub, hz, map_nsmul, zero, sub_self])
  change n • v = x at hv
  exact ⟨(ι X m).H i v + w, by rw [smul_add, ← map_nsmul, hv, hx, sub_add_cancel]⟩

lemma lift_bijective {A : Type*} {B : Type*} {C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (ρ : B →+ C)
    (ha : ∀ x : A, p^(m+1) • x = 0)
    (hb : ∀ y : B, p^(m+1) • y = 0)
    (hs : Surjective (fun x => ρ (f x)))
    (hk : ∀ x, ρ (f x) = 0 → ∃ w, p • w = x)
    (hr : ∀ y, ρ y = 0 → ∃ w, p • w = y)
    (ht : ∀ y, p^m • y = 0 → ρ y = 0) :
    Bijective f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hd n (hn : n ≤ m+1) : ∃ w, p^n • w = x := by
      induction n with
      | zero => exact ⟨x, by simp⟩
      | succ n ih =>
        obtain ⟨w,hw⟩ := ih (by omega)
        have he : p^m • f w = 0 := by
          rw [← Nat.sub_add_cancel (show n ≤ m by omega), pow_add, mul_smul,
            ← map_nsmul, hw, hx, smul_zero]
        obtain ⟨v,rfl⟩ := hk w (ht _ he)
        exact ⟨v, by rw [pow_succ, mul_smul, hw]⟩
    obtain ⟨w,rfl⟩ := hd _ le_rfl
    exact ha w
  · intro y
    have hd n : ∃ x z, f x + p^n • z = y := by
      induction n with
      | zero => exact ⟨0, y, by simp⟩
      | succ n ih =>
        obtain ⟨x,z,he⟩ := ih
        obtain ⟨a,ha'⟩ := hs (ρ z)
        beta_reduce at ha'
        obtain ⟨w,hw⟩ := hr (z - f a) (by rw [map_sub, ha', sub_self])
        exact ⟨x + p^n • a, w, by rw [map_add, map_nsmul, pow_succ, mul_smul, hw,
          add_assoc, ← smul_add, add_sub_cancel, he]⟩
    obtain ⟨x,z,he⟩ := hd (m+1)
    exact ⟨x, by rwa [hb, add_zero] at he⟩

end modCone

open modCone in
/-- Lift a derived reduction through powers, when targets have cohomology
in isolated degrees and satisfy two flatness conditions on reduction. -/
theorem Hom.ModCone.of_power {f : X ⟶ₖ Y} (ρ : Y ⟶ₖ Z)
    (hf : p^(m+1) • f = 0)
    (h : (ρ.comp f).ModCone p)
    (hZ : ∀ i, Subsingleton (Z.H i) ∨ Subsingleton (Z.H (i+1)))
    (hy : ∀ i (y : Y.H i), p^(m+1) • y = 0)
    (hr : ∀ i y, ρ.H i y = 0 → ∃ w, p • w = y)
    (ht : ∀ i y, p^m • y = 0 → ρ.H i y = 0) :
    f.ModCone (p^(m+1)) := by
  refine ⟨hf, fun i => ?_⟩
  have e : p^(m+1) = p * p^m := pow_succ' ..
  let g := (ρ.comp f).modDesc p h.zero
  have he : ρ.comp (f.modDesc _ hf) = g.comp (reduce X e) := by
    ext; simp [g, modDesc_f_apply, reduce]
  have hh := congrArg (fun a => a.H i) he
  simp only [Hom.comp_H] at hh
  have hv j (hz : Subsingleton (Z.H j)) : Subsingleton ((X.modCone p).H j) :=
    ⟨fun _ _ => (h.qiso j).1 (hz.elim ..)⟩
  refine lift_bijective _ (ρ.H i) modCone.zero (hy i) ?_ ?_ (hr i) (ht i)
  · rcases hZ i with hi | hi
    · exact fun _ => ⟨0, hi.elim ..⟩
    change Surjective ⇑((ρ.H i).comp _)
    rw [hh]
    exact (h.qiso i).2.comp (reduce_surjective e (vanishing_pow (hv _ hi) _))
  · intro x hx
    rcases hZ i with hi | hi
    · exact ⟨0, (vanishing_pow (hv _ hi) (m+1)).elim ..⟩
    apply (reduce_eq_zero e (hv _ hi) x).mp
    apply (show Bijective (g.H i) from h.qiso i).1
    rwa [map_zero, ← AddMonoidHom.comp_apply, ← hh]

lemma modCone_one {f : X ⟶ₖ Y} (hf : f = 0) (hy : Y.Acyclic) :
    f.ModCone 1 :=
  ⟨by simpa, fun i => bijective_of_subsingletons _
    (by rw [modCone.vanishing]; simp only [one_smul]; exact ⟨surjective_id, injective_id⟩)
    (hy i)⟩

end OAI.NumberTheory.Transcendence.Cx
