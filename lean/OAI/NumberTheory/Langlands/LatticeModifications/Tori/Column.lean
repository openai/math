module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Approx

@[expose] public section
noncomputable section

/-! # Frames of the diagonal pose

Formulas that are independent of chosen order. A frame is specified by
its diagonal entries; vertices specified by the set of preceding legs.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

variable {n : ℕ} {E Leg : Type} [Fintype Leg] (θ : Equiv.Perm E)
  (c : Leg → Cochar n E) (D : Cochar n E) (s : Finset Leg)

open Classical in
/-- Reduction degree exponents for the vertex. -/
def color : Cochar n E :=
  -D - ∑ i ∈ sᶜ, c i

lemma vertex_powers {G : Type} [CommGroup G] (x : G) :
    vertex (factors c (fun _ => x)) (powv x (-D)) s = powv x (color c D s) := by
  classical
  rw [vertex,color,div_eq_mul_inv, sub_eq_add_neg,powv_add,powv_neg _ (∑ _ ∈ _,_),powv_sum]
  rfl

lemma goodD_disp (hc : ∑ i, c i = 0) (k : Leg → ℤ) :
    GoodD θ (fold c θ k) (disp c θ k) := by
  simpa only [zero_add] using (GoodD.zero θ c hc).fold k

variable {θ c D} in
lemma GoodD.add {D' : Cochar n E} (h : GoodD θ c D) (h' : shift θ D' = D') :
    GoodD θ c (D + D') := by rw [GoodD,map_add,h,h',add_right_comm]

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

def column (θ : Equiv.Perm E) (c : Leg → Cochar n E) (z : Leg → (Frame p K)ˣ)
    (D : Cochar n E) (s : Finset Leg) : DVec n E (Frame p K)ˣ :=
  vertex (factors c z) (endpoint θ c z D) s

variable {θ c D} [Finite E] [DiagLaw] {z : Leg → (Frame p K)ˣ}

omit [Finite E] [DiagLaw] in
@[simp] lemma column_final : column θ c z D Finset.univ = endpoint θ c z D := vertex_final ..

lemma column_start (hz : Clean z) (h : GoodD θ c D) :
    column θ c z D ∅ = vfrob θ FF (endpoint θ c z D) := (isEnd hz h).closed.vertex_start

lemma column_pu (h : GoodD θ c D) :
    column θ c (fun _ => (pu : (Frame p K)ˣ)) D s = powv pu (color c D s) := by
  rw [column,endpoint_pu h,vertex_powers]

lemma red_column (hz : Clean z) (h : GoodD θ c D) :
    vmap red (column θ c z D s) = powv (Laurent.pu p (resField K)) (color c D s) := by
  rw [column,vmap_vertex,(isEnd hz h).image,
    show red ∘ z = fun _ => Laurent.pu p (resField K) from funext hz,vertex_powers]

lemma trim_column [DiagApprox] (hz : Clean z) (h : GoodD θ c D)
    {d : ℝ} (hd : ∀ i, trim d (z i) = trim d pu) :
    vmap (trim d) (column θ c z D s) = vmap (trim d) (powv pu (color c D s)) := by
  rw [column,vmap_vertex,DiagApprox.eq (isEnd hz h) (isEnd_pu h) hd,
    show trim d ∘ z = fun _ => trim d pu from funext hd, vmap_powv,vertex_powers,vmap_powv]

lemma endpoint_add (hz : Clean z) (h : GoodD θ c D)
    {D' : Cochar n E} (h' : shift θ D' = D') :
    endpoint θ c z (D+D') = powv pu (-D') * endpoint θ c z D := by
  apply IsEnd.endpoint_eq
  constructor
  · rw [Closed,map_mul,vfrob_powv,map_neg,FF_pu,h',mul_assoc,(isEnd hz h).closed]
  · rw [map_mul,vmap_powv,red_pu,(isEnd hz h).image,add_comm,neg_add,powv_add]

lemma column_add (hz : Clean z) (h : GoodD θ c D)
    {D' : Cochar n E} (h' : shift θ D' = D') :
    column θ c z (D+D') s = powv pu (-D') * column θ c z D s := by
  classical
  rw [column,column,endpoint_add hz h h',vertex,vertex,mul_div_assoc]

theorem column_shift (hz : Clean z) (h : GoodD θ c D) (k : Leg → ℤ) (t : ℤ) :
    (vfrob θ FF ^ t) (column θ (fold c θ k) (turn FF z k) (D + disp c θ k) s) =
      recut (vfrob θ FF) (factors c z) (endpoint θ c z D)
        (k + pending s + fun _ => t) := by
  rw [column, ((isEnd hz h).recut hz k).endpoint_eq, ← turn_factors,(isEnd hz h).closed.vertex_iter]

theorem column_recut (hz : Clean z) (h : GoodD θ c D) (k : Leg → ℤ) (t : ℤ)
    (s' : Finset Leg)
    (e : k + pending s + (fun _ => t) = pending s') :
    (vfrob θ FF ^ t) (column θ (fold c θ k) (turn FF z k) (D + disp c θ k) s) =
      column θ c z D s' := by
  rw [column_shift s hz h, e, ← vertex_eq_recut];rfl

variable (θ)

theorem column_actual (hc : ∑ i, c i = 0) (β : (Frame p K)ˣ)
    (hβ : red β = Laurent.pu p (resField K)) (k : Leg → ℤ) (t : ℤ) :
    (vfrob θ FF ^ t) (column θ (fold c θ k) (turn FF (fun _ => β) k) (disp c θ k) s) =
      recut (vfrob θ FF) (factors c (fun _ => β)) 1
        (k + pending s + fun _ => t) := by
  rw [column,endpoint_actual θ hc β hβ, ← turn_factors,
    (closed_actual θ FF c β hc).vertex_iter]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
