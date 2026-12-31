module

public import OAI.NumberTheory.Langlands.LatticeModifications.Parade.Square


/-!
# Geometric eligibility

Ideal quakes: all MS chamber and wall settings with neutral word profile,
standard tags, exchange pair divided by distinct depths. No assumptions
on exterior tag agreement or common power-series parameters needed here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade

open Supply FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q q' : l.Quake} {z : S.Leg}

open MGL

private theorem associated_norm {x y : StringTag p} (h : Associated x.α y.α) :
    ‖x.α.coeff 0‖ = ‖y.α.coeff 0‖ := by
  have le {x y : StringTag p} (d : y.α ∣ x.α) :
      ‖x.α.coeff 0‖ ≤ ‖y.α.coeff 0‖ := by
    obtain ⟨w,e⟩ := d
    rw [e, ← WittVector.constantCoeff_apply, map_mul]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (w.coeff 0).property)
  exact (le h.symm.dvd).antisymm (le h.dvd)

theorem exchange {i j : S.Leg} {x y} {hx hy}
    (adj : q.shape.Adjacent i j)
    (e : q.tag (.inl i) = Tag.standard p.val x hx)
    (f : q.tag (.inl j) = Tag.standard p.val y hy)
    (d : ‖x‖ ≠ ‖y‖) : q.Divided := by
  have neg {t} {h} : ((Tag.standard p.val t h : StringTag p).α.coeff 0) = -t := by
    rw [Tag.standard_α,← WittVector.constantCoeff_apply,map_sub,WittVector.constantCoeff_apply,
       WittVector.coeff_p_zero, WittVector.constantCoeff_apply,WittVector.teichmuller_coeff_zero,
       zero_sub]
  exact .inr ⟨_,_,adj,by rwa [e,f,neg,neg,norm_neg,norm_neg]⟩

theorem ideal_iff : Ideal q ↔
    Neutral l.perm (q.profile false).word ∧ q.Standard ∧ q.Divided := by
  refine ⟨fun i => ⟨i.legal.neutral _,i.standard,i.divided⟩, ?_⟩
  rintro ⟨n,std,d⟩
  refine ⟨⟨fun s => n.perm ?_, ?_⟩, d, std⟩
  · have h : (q.shape.order false).Perm (q.shape.order s) :=
      (List.perm_ext_iff_of_nodup (q.shape.nodup _) (q.shape.nodup _)).mpr
        (fun i => iff_of_true (q.shape.mem _ i) (q.shape.mem _ i))
    exact h.map _
  · rcases d with d|⟨_,_,adj,ne⟩
    · exact .inl d
    · exact .inr ⟨_,_,adj,fun h => ne (associated_norm h)⟩

private abbrev Lit (u : StringTag p) := ∃ x h, u = Tag.standard p.val x h

private theorem frob (u : StringTag p) : Lit u ↔ Lit (Tag.F 1 u) := by
  let e := AG.pfrobEquiv (unitBall (Tilt p.val (Cp p.val))) p.val
  have iff x : ‖x‖ < 1 ↔ ‖e x‖ < 1 := by
    change _ ↔ ‖x ^ p.val‖ < 1
    rw [norm_pow]
    exact ⟨fun h => pow_lt_one₀ (norm_nonneg _) h p.property.ne_zero,
      fun h => lt_of_not_ge (fun g => h.not_ge (one_le_pow₀ g))⟩
  have f x (h : ‖x‖ < 1) :
      Tag.F 1 (Tag.standard p.val x h) = Tag.standard p.val (e x) ((iff x).mp h) := by
    simpa [e] using Tag.F_standard 1 x h (by rw [zpow_one]; exact (iff x).mp h)
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,_,f x h⟩
  · rintro ⟨y,g,uy⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,(iff _).mpr g,?_⟩
    have a := congrArg (Tag.F (-1)) (uy.trans (f x ((iff _).mpr g)).symm)
    simpa only [← Tag.F_add,neg_add_cancel,Tag.F_zero] using a

theorem rotate (r : Rotate z q false q' false)
    (o : q.shape.Ordinary) (o' : q'.shape.Ordinary) :
    Ideal q ↔ Ideal q' := by
  rw [ideal_iff,ideal_iff]
  refine and_congr ?_ (and_congr ?_ (iff_of_true (.inl o) (.inl o')))
  · obtain ⟨m,s,t⟩ := r.shape.order
    have e : m.map q'.shape.step = m.map q.shape.step := List.map_congr_left fun i hi =>
      r.shape.step_leg i (fun h =>
        (List.nodup_cons.mp (t ▸ q'.shape.nodup false)).1 (h ▸ hi))
    change Neutral l.perm ((q.shape.order false).map q.shape.step) ↔
      Neutral l.perm ((q'.shape.order false).map q'.shape.step)
    rw [s,t,List.map_cons,List.map_append,List.map_singleton,r.shape.step_i,e]
    exact Neutral.rotate_iff.symm
  · apply forall_congr'
    rintro (i|j)
    · by_cases h : i = z
      · subst i; rw [r.tag_i]; exact frob _
      · rw [r.tag_leg i h]
    · rw [r.tag_aux]

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
