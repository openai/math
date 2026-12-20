module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Defect

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open scoped Classical

namespace Dance

/-! Two counting devices for finite-group defects. -/

variable {G A B C : Type*} [Group G] [Finite G]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable {r : Dance G A} {s : Dance G B} {t : Dance G C} {i : A →+ B} {p : B →+ C}

lemma Short.clasp (ses : Short r s t i p)
    (Q : Subgroup G) {g : G} (gen : Subgroup.zpowers g = Q)
    {X : Type*} (a : X → A) (sep : ∀ x y, a x - a y ∈ (r.sweep Q).range → x = y)
    (hit : ∀ x, i (a x) ∈ (s.sweep Q).range) :
    Nonempty (X ↪ t.Minus Q g) := by
  choose b hb using hit
  let c (x) : (t.sweep Q).ker := ⟨p (b x), by
    rw [AddMonoidHom.mem_ker, ← ses.right.map_sweep,hb,ses.vanish]⟩
  refine ⟨⟨(t.minus Q g) ∘ c, fun x y e ↦ sep x y ?_⟩⟩
  obtain ⟨l,hl⟩ := (t.minus_zero Q g (c x - c y)).mp
    (by rw [map_sub]; exact sub_eq_zero.mpr e)
  obtain ⟨z,rfl⟩ := ses.surj l
  obtain ⟨d,hd⟩ := (ses.exact (b x - b y - s.delta g z)).mp (by
    rw [map_sub,map_sub,delta_apply,map_sub,ses.right,← delta_apply,hl]; exact sub_self _)
  exact ⟨d,ses.inj (by rw [ses.left.map_sweep,hd,map_sub,delta_apply,map_sub,map_sub,
    s.sweep_act Q
    (gen ▸ Subgroup.mem_zpowers g), sub_self,sub_zero,hb,hb,map_sub])⟩

lemma brace {P F : Type*} [AddCommGroup P] [AddCommGroup F]
    (H : A →+ P) (σ : A →+ F) (surj : Function.Surjective σ)
    (φ : P →+ C) (ψ : F →+ C)
    (kill : ∀ a, φ (H a) = 0)
    (gen : ∀ c, ∃ p f, c = φ p + ψ f)
    (q : P →+ B) (ker : ∀ p, q p = 0 ↔ p ∈ σ.ker.map H) :
    ∃ k : B → C, Function.Surjective
      (fun x : B × H.ker ↦ k x.1 + ψ (σ x.2.val)) := by
  let s := Function.invFun φ
  let e (x : P × A) := q (s (φ x.1) + H x.2)
  let t := Function.invFun e
  refine ⟨fun b ↦ φ (t b).1 + ψ (σ (t b).2), fun c ↦ ?_⟩
  obtain ⟨p,f,rfl⟩ := gen c
  obtain ⟨a,rfl⟩ := surj f
  let b := e (p,a)
  have eq : q (s (φ p) + H a) = q (s (φ (t b).1) + H (t b).2) :=
    (Function.invFun_eq (f := e) ⟨(p,a),rfl⟩).symm
  obtain ⟨u, hu, eu⟩ := (ker _).mp ((map_sub q _ _).trans (sub_eq_zero.mpr eq))
  have sp (p) : φ (s (φ p)) = φ p := Function.invFun_eq ⟨p,rfl⟩
  have pe : φ (t b).1 = φ p := by
    have := congrArg φ eu
    symm; simpa [kill,sp,sub_eq_zero] using this.symm
  rw [pe, add_sub_add_left_eq_sub] at eu
  refine ⟨⟨b, a-(t b).2-u, by rw [AddMonoidHom.mem_ker,map_sub,map_sub,eu,sub_self]⟩, ?_⟩
  simp [pe,show σ u = 0 from hu]

lemma sandwich {d : ℕ} {F : Type*} [AddCommGroup F]
    [Finite C] [Finite B] (σ : A →+ F) (ψ : F →+ C)
    (finite : Finite A)
    (low : d * Nat.card A ≤ Nat.card C)
    (high : ∃ k : B → C, Function.Surjective (fun x : B × A ↦ k x.1 + ψ (σ x.2)))
    (upper : Nat.card B ≤ d) :
    Nat.card B = d ∧ Function.Injective σ ∧ Nat.card C = d * Nat.card A := by
  obtain ⟨k,s⟩ := high
  have eq : Nat.card (B × A) = Nat.card C :=
    le_antisymm (by rw [Nat.card_prod]; exact (Nat.mul_le_mul_right _ upper).trans low)
      (Nat.card_le_card_of_surjective _ s)
  have he : Nat.card B = d := le_antisymm upper ((mul_le_mul_iff_left₀
    (Nat.card_pos (α := A))).mp (by simpa [← eq,Nat.card_prod] using low))
  refine ⟨he, fun x y e ↦ ?_, by rw [← eq,Nat.card_prod,he]⟩
  suffices (0,x) = ((0,y) : B × A) by exact congrArg Prod.snd this
  exact (s.bijective_of_nat_card_le eq.le).injective (by simp [e])

def Sync.up (h : r.Sync s i) (Q : Subgroup G) : r.Plus Q →+ s.Plus Q :=
  QuotientAddGroup.lift _
    ((s.plus Q).comp ((i.comp (r.fixed Q).subtype).codRestrict (s.fixed Q)
      (fun x ↦ h.map_fixed x.prop))) (by
        rintro x ⟨y,e⟩
        exact (s.plus_zero ..).mpr ⟨_,(h.map_sweep Q y).symm.trans (congrArg i e)⟩)

lemma Sync.up_plus (h : r.Sync s i) (Q : Subgroup G) (x) :
    h.up Q (r.plus Q x) = s.plus Q ⟨i x.val,h.map_fixed x.prop⟩ := rfl

lemma plus_trivial {Q : Subgroup G} (gen : ∀ x ∈ r.fixed Q, x ∈ (r.sweep Q).range)
    (x : r.Plus Q) : x = 0 := by
  obtain ⟨x,rfl⟩ := r.plus_surj Q x
  exact (r.plus_zero Q x).mpr (gen _ x.prop)

lemma int_mod {Q : Subgroup G} {x : ℤ} (h : x ∈ ((trivial G ℤ).sweep Q).range) :
    (x : ZMod (Nat.card Q)) = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [sweep_card _ _ (show a ∈ (trivial G ℤ).fixed Q from fun _ _ ↦ rfl)]
  simp

end Dance

end OAI.NumberTheory.RankCircuits.XL.Seed
