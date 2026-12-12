module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Comparison
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Frame changes and transport of extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I J : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
variable {V W : RSys K I n} {u v : n → ℂ} {h : J → I}
variable {F : GL n ℂ}

/-- Transport the kernel across an isomorphism at restricted level. -/
theorem transport_on_kernel {U : RSys K J n}
    (hf : (V.restrict K h).IsHom U F.val) :
    ∃ W : RSys K I n, V.IsHom W F.val ∧ W.restrict K h = U := by
  obtain ⟨d,rd,rfl⟩ := hf.exists_changeFrames
  exact ⟨V.changeFrames F d, isHom_changeFrames
    (isRationalPoint_gl_iff.mpr hf.rat) rd, rfl⟩

theorem transport_extension {t : I → n → ℂ}
    (hf : V.IsHom W F.val)
    (r : IsRationalPoint ℚ (v - F.val *ᵥ u))
    (hc : ∀ i, t (h i) = u - (V.T (h i)).val *ᵥ u) :
    ∃ s : I → n → ℂ, (∀ i, s (h i) = v - (W.T (h i)).val *ᵥ v) ∧
      (V.affineExtension u t).IsHom (W.affineExtension v s)
        (glAffine F (v - F.val *ᵥ u)).val := by
  exact ⟨_, fun i => by rw [hc i, push_centered hf],
    hom_glAffine hf r (fun _ => rfl)⟩

theorem restrict_affineExtension (K' : IntermediateField ℚ ℂ)
    {t : I → n → ℂ}
    (hc : ∀ i, t (h i) = u - (V.T (h i)).val *ᵥ u) :
    (V.affineExtension u t).restrict K' h = (V.restrict K' h).centeredExtension u := by
  refine RSys.ext rfl (funext fun i => ?_)
  rw [restrict_T, affineExtension_T, centeredExtension_T, restrict_T, hc]

end OAI.NumberTheory.Transcendence.Groups.RSys

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix

variable {O : Orbit} {m : ℕ}

private theorem sum_vec (F : GL O ℂ) (x : O.Ax → ℂ) :
    (glSum (F,1)).val *ᵥ x =
      Sum.elim (F.val *ᵥ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) :=
    funext fun i => by cases i <;> rfl
  nth_rw 1 [e]
  rw [glSum_val, fromBlocks_mulVec_sumElim_diag, Units.val_one, one_mulVec]

/-- Rebase the plus part in any other rational basis. We obtain a new packet
and they are isomorphic. -/
theorem Packet.rebase_plus (p : Packet O m) (F : GL O ℂ)
    (r : IsRationalPoint ℚ F) :
    ∃ q : Packet O m, p.IsIso q (glSum (F,1)) ∧ q.plus = F.val *ᵥ p.plus := by
  let G : GL O.Ax ℂ := glSum (F,1)
  have rg : IsRationalPoint ℚ G := by
    intro σ hσ
    simp [G, twist_glSum, r σ hσ]
  let U := p.V.changeFrames G 1
  have hom : p.V.IsHom U G.val :=
    RSys.isHom_changeFrames rg isRationalPoint_one
  have eq : G * O.c = O.c * G := by
    simp [G, Orbit.c, ← map_mul]
  have cu : O.c.val *ᵥ (G.val *ᵥ p.u) = twist conjGal (G.val *ᵥ p.u) := by
    rw [mulVec_mulVec, ← Units.val_mul, ← eq, Units.val_mul,
      ← mulVec_mulVec, p.cu, twist_matrix_mulVec, hom.rat conjGal (.rat _)]
    rfl
  refine ⟨⟨U,G.val *ᵥ p.u,p.pureWeight.of_epi hom (mbij_gl G).2,cu, ?_⟩,
    ⟨hom, ?_⟩, ?_⟩
  · rw [sum_vec]
    exact p.regulator
  · change IsRationalPoint ℚ (G.val *ᵥ p.u - G.val *ᵥ p.u)
    rw [sub_self]; exact isRationalPoint_zero
  · exact congrArg (· ∘ Sum.inl) (sum_vec F p.u)

end OAI.NumberTheory.Transcendence.MixedTate.Modular
