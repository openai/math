module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair

/-!
# Residual covariance of Hasse graphs

Positive shrinks of the back map on lattices between pM and M only use
the residual zip, given N.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
  {A B : Type} [CommRing A] [CommRing B] [ZeroCast A p] [ZeroCast B p]
  [PerfectRing A p] [PerfectRing B p]
  {x y : Pair p D n A} {s : Sig b n} {g : MatUnit n (Ghost p A)}

lemma Graph.Full.mapped {z : x.Graph s} (hz : z.Full) (φ : A →+* B) :
    (z.map φ).Full := by
  intro i j
  rw [← map_U, ← map_rail]
  change _ = ((z.C _ _).map _).sub ⊔ _
  rw [Lat.map_sub, Lat.map_sub, Lat.map_sub, hz]
  exact eq_of_forall_ge_iff fun _ => by simp only [spanMap_le, sup_le_iff]

lemma HasSig.mapped (h : x.HasSig s) (φ : A →+* B) : (x.map φ).HasSig s :=
  ⟨_, h.choose_spec.mapped φ⟩

lemma backGauge_back (x y : Pair p D n A) (g) (L) :
    Lat.gauge (x.backGauge y g) (x.back L) = y.back (Lat.gauge g L) := by
  simp only [back, backGauge, Lat.map_gauge, ← Lat.gauge_mul, inv_mul_cancel_right]

lemma gauge_pre {L M : Lat p n A} (e : Lat.gauge g L = M) {v} :
    MatUnit.aut g v ∈ M.sub ↔ v ∈ L.sub := by
  subst M
  rw [Lat.gauge, Lat.mem_transport_iff, LinearEquiv.symm_apply_apply]

lemma gauge_pre_shrink {L M : Lat p n A} (e : Lat.gauge g L = M) (i) {v} :
    MatUnit.aut g v ∈ (shrinkBy i M).sub ↔ v ∈ (shrinkBy i L).sub :=
  gauge_pre (by rw [(Lat.shrinkHom_gauge _).shrink, e])

namespace Arrow

lemma mapped (a : x.Arrow y g) (φ : A →+* B) :
    (x.map φ).Arrow (y.map φ) (MatUnit.map (Ghost.map φ) g) := by
  refine ⟨by rw [← map_M, ← map_M, ← Lat.map_gauge, a.gauge_M],
    by rw [← map_N, ← map_N, ← Lat.map_gauge, a.gauge_N], ?_⟩
  have eq : (x.map φ).backGauge (y.map φ) (MatUnit.map (Ghost.map φ) g) =
      MatUnit.map (Ghost.map φ) (x.backGauge y g) := by
    simp only [backGauge, map_mul, map_inv]
    congr 2
    change MatUnit.map (RingHom.comp ..) _ = MatUnit.map (RingHom.comp ..) _
    rw [← Ghost.map_comp, ← Ghost.map_comp,
      show φ.comp (pfrobPow A p (-(D : ℤ))) = (pfrobPow B p _).comp φ from
        RingHom.ext (map_pfrobPow _ _ _)]
  rw [eq, ← map_N, ← map_N, ← Lat.map_shrink]
  let act (h : MatUnit n (Ghost p A)) :=
    (MatUnit.aut (MatUnit.map (Ghost.map φ) h)).toLinearMap.restrictScalars (WittVector p B)
  change (x.N.map φ).sub ≤ Submodule.comap (act g - act (x.backGauge y g)) ((shrinkBy 1 y.N).map φ).sub
  apply spanMap_le.mpr
  intro v hv
  change MatUnit.aut _ (Ghost.map φ ∘ v) - MatUnit.aut _ (Ghost.map φ ∘ v) ∈
    ((shrinkBy 1 y.N).map φ).sub
  rw [MatUnit.aut_map, MatUnit.aut_map]
  have := (Lat.baseMap φ _ ⟨_, a.congrN v hv⟩).property
  change Lat.mapVec φ (_ - _) ∈ ((shrinkBy 1 y.N).map φ).sub at this
  rw [map_sub] at this
  exact this

lemma backN (a : x.Arrow y g) : Lat.gauge (x.backGauge y g) x.N = y.N := by
  rw [N, backGauge_back, a.gauge_M]
  rfl

lemma rev (a : x.Arrow y g) : y.Arrow x g⁻¹ := by
  refine ⟨by rw [← a.gauge_M, ← Lat.gauge_mul, inv_mul_cancel, Lat.gauge_one],
    by rw [← a.gauge_N, ← Lat.gauge_mul, inv_mul_cancel, Lat.gauge_one], fun v hv => ?_⟩
  have eq : y.backGauge x g⁻¹ = (x.backGauge y g)⁻¹ := by simp [backGauge, mul_assoc]
  obtain ⟨u, rfl⟩ := (MatUnit.aut g).surjective v
  rw [eq, ← gauge_pre_shrink a.backN, map_sub, map_inv, map_inv]
  rw [← LinearEquiv.mul_apply _ _ u, inv_mul_cancel,
    ← LinearEquiv.mul_apply _ _ (MatUnit.aut g u), mul_inv_cancel]
  simpa using Submodule.neg_mem _ (a.congrN _ ((gauge_pre a.gauge_N).mp hv))

lemma same_margin (a : x.Arrow y g) (h : x.Margin b) : y.Margin b := by
  refine ⟨h.pos, ?_, ?_⟩ <;>
    simp only [← a.gauge_N, ← a.gauge_M, ← (Lat.shrinkHom_gauge g).shrink] <;>
    apply (Lat.shrinkHom_gauge g).mono
  · exact h.first
  · exact h.last

lemma rail_move (a : x.Arrow y g) (j : Fin (2*b+1)) :
    Lat.gauge g (x.rail b j) = y.rail b j := by
  rw [rail, (Lat.shrinkHom_gauge _).shrink, a.gauge_N]; rfl

lemma floor_move (a : x.Arrow y g) : Lat.gauge g (shrinkBy 1 x.M) = shrinkBy 1 y.M :=
  by rw [(Lat.shrinkHom_gauge _).shrink, a.gauge_M]

lemma block_move (a : x.Arrow y g) {L : Lat p n A} (h : shrinkBy 1 x.N ≤ L) (h' : L ≤ x.N) :
    Lat.gauge g L = Lat.gauge (x.backGauge y g) L := by
  apply le_antisymm
  · have h1 : shrinkBy 1 y.N ≤ Lat.gauge (x.backGauge y g) L := by
      rw [← a.backN, ← (Lat.shrinkHom_gauge _).shrink]
      exact (Lat.shrinkHom_gauge _).mono h
    intro v hv
    obtain ⟨v,hv',rfl⟩ := (Lat.mem_transport ..).mp hv
    exact (Submodule.sub_mem_iff_left _ ((gauge_pre rfl).mpr hv')).mp
      (h1 (a.congrN _ (h' hv')))
  · have h1 : shrinkBy 1 y.N ≤ Lat.gauge g L := by
      rw [← a.gauge_N, ← (Lat.shrinkHom_gauge _).shrink]
      exact (Lat.shrinkHom_gauge _).mono h
    intro v hv
    obtain ⟨v,hv',rfl⟩ := (Lat.mem_transport ..).mp hv
    exact (Submodule.sub_mem_iff_right _ ((gauge_pre rfl).mpr hv')).mp
      (h1 (a.congrN _ (h' hv')))

lemma U_move (a : x.Arrow y g) (z : x.Graph s) (i j) :
    Lat.gauge g (z.U i j) = y.lift j (Lat.gauge g (z.R (s.go i j))) := by
  have mon : Monotone x.back :=
    (Lat.shrinkHom_gauge _).mono.comp (Lat.map_mono _)
  rw [Graph.U, lift, lift, (Lat.shrinkHom_gauge _).shrink,
    a.block_move, backGauge_back]
  · rw [N, ← back_shrink]
    exact mon (z.R_step _).le
  · exact mon (z.R_top ▸ z.R_mono le_top)

def moveGraph (a : x.Arrow y g) (z : x.Graph s) : y.Graph s where
  R i := Lat.gauge g (z.R i)
  R_top := by rw [z.R_top, a.gauge_M]
  R_bot := by rw [z.R_bot, a.floor_move]
  R_mono := (Lat.shrinkHom_gauge _).mono.comp z.R_mono
  R_step i := by rw [← a.floor_move]; exact (z.R_step i).gauge _
  C i j := Lat.gauge g (z.C i j)
  C_zero i := by rw [z.C_zero]
  C_last i := by rw [z.C_last,a.rail_move]
  C_le i j := by rw [← a.rail_move]; exact (Lat.shrinkHom_gauge _).mono (z.C_le ..)
  C_step i j := (z.C_step i j).gauge _
  enter i j := by rw [← a.U_move]; exact (Lat.shrinkHom_gauge _).mono (z.enter i j)

lemma gauge_U (a : x.Arrow y g) (z : x.Graph s) (i j) :
    Lat.gauge g (z.U i j) = (a.moveGraph z).U i j := a.U_move ..

lemma move_full (a : x.Arrow y g) {z : x.Graph s} (hz : z.Full) :
    (a.moveGraph z).Full := by
  intro i j
  have e (L : Lat p n A) : (Lat.gauge g L).sub =
      L.sub.map ((MatUnit.aut g).toLinearMap.restrictScalars (WittVector p A)) :=
    Submodule.ext fun v => Lat.mem_transport ..
  rw [← a.gauge_U, ← a.rail_move]
  change _ = (Lat.gauge _ _).sub ⊔ _
  rw [e,e,e,hz,Submodule.map_sup]

theorem move_hasSig (a : x.Arrow y g) : x.HasSig s ↔ y.HasSig s :=
  ⟨fun ⟨_,h⟩ => ⟨_,a.move_full h⟩,fun ⟨_,h⟩ => ⟨_,a.rev.move_full h⟩⟩

end Arrow
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
