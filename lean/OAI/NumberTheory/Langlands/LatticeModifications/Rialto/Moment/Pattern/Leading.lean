module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.CenterWarp

/-!
# Leading term

Since the bare moment only detects its leading power after enough
horizontal insertions, the transfer formula for marked lead
just inserts the graph polynomial in bare lead.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type} [Finite ι]

namespace Pattern

variable {P : Pattern ι} {n : ℕ}

lemma tips (h : P.Sound n) (F : StencilForm n (Width ι)) :
    (P.form F).Tips P.m := by
  intro ls hls ks
  by_cases htop : ls.length + ks.length = n
  · have hlow : ks.length < P.m := by
      rw [h.dim] at htop
      omega
    rw [table_form h, List.map_append, List.prod_append, mul_comm]
    have e :
        ((ls.map (fun x => (x, 0))).map line).prod = place (ls.map leaf).prod := by
      simp [map_list_prod, List.map_map, Function.comp_def]
    rw [e, revolve_place, revolve_small h.upright (homogeneous_lines ks) hlow, zero_mul, map_zero]
  · exact (P.form F).vanish (by rwa [List.length_append, List.length_map])

private lemma pair_lead (F : StencilForm n (Width ι)) (j : ℕ) (ls : List ι) :
    pair F (ver ^ j * (ls.map hor).prod) = F.lead j (ls.map Regalia.kronecker) := by
  rw [StencilForm.lead, ← pair_lines, List.map_append, List.prod_append, mul_comm (ver ^ j)]
  simp [List.map_map, Function.comp_def, line_hor, leaf_kron]

private lemma normal_lead (h : P.Sound n) (F : StencilForm n (Width ι))
    (ht : F.Tips (P.m + P.b)) {ls : List ι} (hlen : ls.length = P.m + P.b) :
    pair F (P.north * (ls.map hor).prod) = F.lead P.a (ls.map Regalia.kronecker) := by
  rw [← pair_lead, ← sub_eq_zero, ← map_sub, ← sub_mul]
  refine h.upright_north.tail (fun p => pair F (p * (ls.map hor).prod) = 0) ?_ ?_ ?_ ?_
  · simp
  · intro p q hp hq; rw [add_mul, map_add, hp, hq, add_zero]
  · intro s p hp; rw [smul_mul_assoc, map_smul, hp, smul_zero]
  · intro j ks hj e
    rw [mul_assoc, ← List.prod_append, ← List.map_append, pair_lead]
    refine ht _ ?_ _
    rw [List.length_map, List.length_append]
    omega

def Picks (P : Pattern ι) (F : StencilForm n (Width ι)) (z : MvPolynomial ι ℚ →ₗ[ℚ] ℝ) : Prop :=
  ∀ ls : List ι, ls.length = P.m + P.b →
    z (ls.map X).prod = F.lead P.a (ls.map Regalia.kronecker)

private lemma normal_lead_poly (h : P.Sound n) {F : StencilForm n (Width ι)}
    (ht : F.Tips (P.m + P.b)) {z} (hz : P.Picks F z)
    {q} (hq : IsHomogeneous q (P.m + P.b)) :
    pair F (P.north * aeval hor q) = z q := by
  refine list_induction hq ?_ ?_ ?_ ?_
  · simp
  · intro _ _ _ _ ih jh
    rw [map_add, mul_add, map_add, ih, jh, map_add]
  · intro r _ _ ih
    rw [map_smul, mul_smul_comm, (pair F).map_smul_of_tower, ih, map_smul]
  · intro ls len
    rw [hz _ len, ← normal_lead h F ht len]
    simp [map_list_prod, List.map_map, Function.comp_def]

lemma lead (h : P.Sound n) {F : StencilForm n (Width ι)}
    (ht : F.Tips (P.m + P.b)) {z} (hz : P.Picks F z)
    {ls : List ι} (hlen : ls.length = P.m) :
    (P.form F).lead P.m (ls.map Regalia.kronecker) =
      z (P.g * (ls.map X).prod) := by
  have eq : aeval hor P.g = readout hor 0 P.east := by
    simpa [g, Function.comp_def] using P.B.map_normal X (aeval (R := ℚ) (hor : ι → _)).toRingHom 0
  rw [← pair_lead, pair_form h, ← place_list_X, revolve_place, revolve_top h.upright,
    ← normal_lead_poly h ht hz, map_mul (aeval hor), eq]
  · simp [map_list_prod, List.map_map, Function.comp_def, mul_assoc]
  rw [Nat.add_comm]
  exact h.homogeneous_g.mul (by simpa [hlen] using homogeneous_list_X (R := ℚ) ls)

lemma warp (h : P.Sound n) {F : StencilForm n (Width ι)}
    (ht : F.Tips (P.m + P.b)) {z} (hz : P.Picks F z)
    {seer : Regalia ι} (hs : seer.Homog P.m) :
    seer.Warp P.m (P.form F) (z (P.g * seer.normal X 0)) :=
  ⟨h.dim, hs, tips h F, z.comp (LinearMap.mulLeft ℚ P.g),
    fun _ len => (lead h ht hz len).symm, rfl⟩

end Pattern
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
