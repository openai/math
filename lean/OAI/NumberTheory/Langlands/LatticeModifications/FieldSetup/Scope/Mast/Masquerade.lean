module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bass
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang
import OAI.NumberTheory.Langlands.LatticeModifications.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.Double
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# The marking-group action on spirits

One frame in the terminal lattice on each dormant factor may be chosen
Frobenius-compatible: the lattice is invariant, so apply integral Lang
to the relative gauge. Two such lattices are therefore related by a
rational marking change there. On active factors it is enough to impose
the degree change, which is constant along Frobenius orbits.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast

open AG _root_.OAI.NumberTheory.Langlands.Witt ADLV Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Mast} {z : S.Timbre p}

private lemma fixed_terminal [IntegralLang p.val S.n S.Emb] (x : a.String z) :
    ∃ H : Gauge S.n S.Emb (Laurent p l.ground.k),
      (x.lat (Fin.last _)).red = Coset.mk _ H ∧
      ∀ e, a.profile.Dormant l.perm e → Gauge.F l.perm H e = H e := by
  classical
  obtain ⟨g,hg⟩ : ∃ g, x.lat (Fin.last _) = Coset.mk _ g := by
    cases x.lat (Fin.last _); exact ⟨_, rfl⟩
  let H := Gauge.map (Frame.red p _) g
  let H' := Gauge.F l.perm H
  have hx : (x.lat (Fin.last _)).red = Coset.mk _ H := by rw [hg]; rfl
  have hx' : (x.lat 0).red = Coset.mk _ H' := by
    rw [x.start,hg,Tags.twist_mk,Coset.red_mk]
    exact congrArg (Coset.mk _) (Tags.red_F ..)

  let B : Gauge S.n S.Emb (Laurent p l.ground.k) := fun e =>
    if a.profile.Dormant l.perm e then (H' e)⁻¹ * H e else 1
  have hB : B.Bounded 0 := by
    apply (bound_iff ..).mpr
    intro e
    unfold B
    split
    · rename_i he
      have h := dormant_pier x he 0
      rw [hx',hx] at h
      exact Coset.mk_eq_iff.mp h ()
    · exact Bound.one

  obtain ⟨X,hX,h⟩ := IntegralLang.solve l.perm hB
  refine ⟨H * X⁻¹,?_,?_⟩
  · rw [hx,Coset.mk_eq_iff]
    intro e
    rw [Pi.mul_apply,inv_mul_cancel_left]
    exact (bound_iff ..).mp hX.inv _
  · intro e he
    rw [map_mul,map_inv,Pi.mul_apply,Pi.mul_apply, Pi.inv_apply, Pi.inv_apply]
    change H' e * _ = H e * _
    have heq : X e = Gauge.F l.perm X e * ((H' e)⁻¹ * H e) := by
      conv_lhs => rw [h]
      rw [Pi.mul_apply]; unfold B; rw [ite_eq_left he]
    rw [heq]
    group

private lemma shifted_terminal (x : a.String z) (j : l.J) :
    (((a.cue z).shift j x).lat (Fin.last _)).red =
      J.gauge j • (x.lat (Fin.last _)).red := by
  rw [Quake.shift_lat,Coset.red,Coset.map_smul,Rig.red_gauge]

public theorem masquerade [IntegralLang p.val S.n S.Emb] (a : l.Mast) :
    a.Masquerade := by
  classical
  intro k
  let b : ℤ := max ((k : ℤ) + k) ((S.n : ℤ) * k + S.n * k)
  refine ⟨_, J.compact_bounded b, fun {z} x y hx hy => ?_⟩
  obtain ⟨X,hX,fX⟩ := fixed_terminal x
  obtain ⟨Y,hY,fY⟩ := fixed_terminal y
  have bx : X.Bounded k := by
    rwa [Tags.String.Bounded, Coset.Bounded, hX] at hx
  have by' : Y.Bounded k := by
    rwa [Tags.String.Bounded, Coset.Bounded, hY] at hy
  let u e := y.mood e - x.mood e
  have hu (e) : u e = degree (Y e) - degree (X e) := by
    unfold u Tags.String.mood
    rw [hX,hY]
    rfl
  have fu (e) : u e = u (l.perm.symm e) := degree_offset y x (Fin.last _) e
  let G : Gauge S.n S.Emb (Laurent p l.ground.k) := fun e =>
    if a.profile.Dormant l.perm e then Y e * (X e)⁻¹
    else diag p _ (oneSpot _ (u e))
  have fg : Gauge.F l.perm G = G := by
    funext e
    rw [F_eq]
    unfold G
    have : a.profile.Dormant l.perm (l.perm.symm e) ↔ a.profile.Dormant l.perm e := by
      rw [← Profile.dormant_next,l.perm.apply_symm_apply]
    by_cases he : a.profile.Dormant l.perm e
    · rw [ite_eq_left he,ite_eq_left (this.mpr he), map_mul,map_inv,← F_eq, ← F_eq, fX e he, fY e he]
    · rw [ite_eq_right he,ite_eq_right (this.not.mpr he), map_diag,← fu]

  let j : l.J := J.mk G fg
  refine ⟨j⁻¹,?_,?_⟩
  · change (J.gauge j⁻¹).Bounded b
    rw [map_inv]
    refine Gauge.Bounded.inv ((bound_iff G b).mpr fun e => ?_)
    have x := (bound_iff ..).mp bx e
    have y := (bound_iff ..).mp by' e
    unfold G
    split
    · exact (y.mul x.inv).mono (le_max_left ..)
    · refine Bound.mono (bound_diag.mpr fun i => ?_) (le_max_right ..)
      unfold oneSpot
      split
      · rw [hu]
        exact (abs_sub ..).trans (_root_.add_le_add y.degree_bound x.degree_bound)
      · rw [abs_zero]
        positivity

  · rw [inv_inv]
    refine (spirit_eq _ y (Fin.last _)).mpr ?_
    rw [shifted_terminal,hX,hY,Coset.smul_mk]
    refine ⟨?_,fun e he => ?_⟩
    · funext e
      change degree (G e * X e) = degree (Y e)
      unfold G
      split
      · rw [inv_mul_cancel_right]
      · rw [degree_mul,degree_diag,total_oneSpot,hu, sub_add_cancel]
    · change Coset.mk _ (fun _ => G e * X e) = Coset.mk _ (fun _ => Y e)
      unfold G
      rw [ite_eq_left he,inv_mul_cancel_right]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast
