module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSpec
public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceSpec

/-!
# More laws for the strata

Étale at supersingular for same-depth prime-to-q moves, forgetting
q-depth, volume fibers and existence.
-/

public section

open AlgebraicGeometry
open CategoryTheory hiding IsConnected

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith.Local Scheme.Hom StrataSpec

variable {q : Nat.Primes} {m n : Lvl} {g : GLAd}

private lemma tangent_sandwich {X Y Z W : Scheme.{0}}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W)
    {k : Type} [Field k] {x : X.pt k} {z : Z.pt k}
    (he : (a ≫ b).pt x = z)
    (h : (a ≫ b).EtaleAt x.support)
    (h' : (b ≫ c).EtaleAt (a.pt x).support) :
    Subsingleton (c.Tangent z) := by
  have h₁ := h.smoothAt.surjective_relD (Category.assoc a b c) he
  have : Subsingleton ((b ≫ c).Tangent (a.pt x)) :=
    (formallyUnramified_iff_subsingleton_tangent _ h'.fpAt.essFiniteType).mp
      h'.formal.formallyUnramified
  constructor
  intro u v
  obtain ⟨u,rfl⟩ := h₁ u
  obtain ⟨v,rfl⟩ := h₁ v
  apply Tangent.dualPt_injective
  rw [relD_dualPt, relD_dualPt, Scheme.pt.pt_comp, Scheme.pt.pt_comp,
    ← relD_dualPt a rfl rfl u, ← relD_dualPt a rfl rfl v]
  rw [Subsingleton.elim (a.relD _ _ u) (a.relD _ _ v)]

lemma wholeMove_point (hg : Dom m n g) (x : (X n).pt (kBar q)) :
    (wholeMove q hg).pt (Fiber.point x (algebraMap (UR q) (kBar q))) =
      Fiber.point ((move hg).pt x) (algebraMap (UR q) (kBar q)) := by
  simp [wholeMove,Fiber.xmap]

lemma wholeMove_etale_one (hm : Safe q m) (e : m ≤ n) (hd : m.depth q = n.depth q)
    {x : (X n).pt (kBar q)} (hx : x.support ∈ Y n) :
    (wholeMove q (Dom.one e)).EtaleAt (wholePt x) := by
  obtain ⟨_,hx⟩ := Models.exists_of_interior (hm.mono e).good_kBar hx
  rw [wholePt_eq, wholeMove, move_one]
  exact (baseUR q).etale hm e hd 1 hx

lemma wholeMove_etale [Surface.Theory] (hm : Safe q m)
    (hg : Dom m n g) (hk : g q ∈ GLq.K q) (hd : m.depth q = n.depth q)
    {x : (X n).pt (kBar q)} (hx : x.support ∈ Y n) :
    (wholeMove q hg).EtaleAt (wholePt x) := by
  rw [wholePt_eq]
  apply Surface.Theory.etaleAt
  · have hk' : g⁻¹ q ∈ GLq.K q := inv_mem hk
    obtain ⟨m',hb,_hm',hd'⟩ := exists_dom_depth n q hk'
    obtain ⟨n',ha,_hn',hd''⟩ := exists_dom_depth m' q hk
    have hab := Dom.one (hb.le.trans ha.le)
    have hbc := Dom.one (hg.le.trans hb.le)
    obtain ⟨z,hz⟩ := (move hab).ac_surjective x
    have hi : z.support ∈ Y n' := (move_interior hab z).mp (hz.symm ▸ hx)
    have eab : wholeMove q ha ≫ wholeMove q hb = wholeMove q hab := by
      unfold wholeMove
      rw [← Fiber.xmap_comp, move_comp_eq _ _ hab (mul_inv_cancel _)]
    have ebc : wholeMove q hb ≫ wholeMove q hg = wholeMove q hbc := by
      unfold wholeMove
      rw [← Fiber.xmap_comp, move_comp_eq _ _ hbc (inv_mul_cancel _)]
    refine tangent_sandwich (wholeMove q ha) (wholeMove q hb) _
      (x := Fiber.point z (algebraMap (UR q) (kBar q))) ?_ ?_ ?_
    · rw [eab, wholeMove_point, hz]
    · rw [eab, ← wholePt_eq]
      exact wholeMove_etale_one (hm.mono hg.le) hab.le (hd''.trans hd').symm hi
    · rw [ebc, wholeMove_point, ← wholePt_eq]
      exact wholeMove_etale_one hm hbc.le (hd.trans hd'.symm) ((move_interior ha z).mpr hi)
  · obtain ⟨_,hy⟩ := Models.exists_of_interior hm.good_kBar ((move_interior hg x).mpr hx)
    rw [← wholePt_eq, wholeMove_wholePt]
    exact hy.regular hm
  · rw [← wholePt_eq, coheight_wholePt]
    exact coheight_whole _

lemma SS.etale [Surface.Theory] (hm : Safe q m)
    (hg : Dom m n g) (hk : g q ∈ GLq.K q) (hd : m.depth q = n.depth q)
    (x : SS q n) :
    (wholeMove q hg).EtaleAt x.wh :=
  wholeMove_etale hm hg hk hd x.property.interior

section

variable {k : Type} [Field k]

lemma move_forget_eq_iff [Moves] (e : m ≤ n)
    (hd : ∀ r ≠ q, m.depth r = n.depth r) (x y : (X n).pt k) :
    (move (Dom.one e)).pt x = (move (Dom.one e)).pt y ↔
      ∃ a : GLq.K q, a.val ∈ GLq.Kp q (m.depth q) ∧
        (move (Dom.single_K n a.property)).pt x = y := by
  rw [move_eq_iff e]
  constructor
  · rintro ⟨b,rfl⟩
    have hb := (mem_K ..).mp b.property
    refine ⟨⟨b.val q, GLq.Kp_le _ _ (hb q)⟩, hb q, ?_⟩
    rw [move_eq _ (Dom.k n (K_le m b.property))]
    rw [mem_K]
    intro r
    by_cases he : r = q
    · subst r; simp [GLAd.single]
    · simpa [GLAd.single, he, ← hd r he] using hb r
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨_,(single_mem_K ..).mpr ha⟩,h⟩

lemma move_away_eq_iff [Moves] (hm : Safe q m) (x y : (X m).pt k) :
    (move (Dom.one hm.away_le)).pt x = (move (Dom.one hm.away_le)).pt y ↔
      ∃ a : GLq.K q, (move (Dom.single_K m a.property)).pt x = y := by
  rw [move_forget_eq_iff hm.away_le (q := q) (fun r h => by rw [hm.depth_away r, ite_eq_right h])]
  simp [hm.depth_away]

end

namespace Fiber

open Limits Scheme.pt

lemma transitive_xmap {X Y : Scheme.{0}} {ι : Type*} {R : Type} [CommRing R]
    (f : X ⟶ Y) (g : ι → (X ⟶ X))
    (h : ∀ {k : Type} [Field k] (x y : X.pt k), f.pt x = f.pt y → ∃ i, (g i).pt x = y)
    {x y : Fiber X R} (he : xmap R f x = xmap R f y) :
    ∃ i, xmap R (g i) x = y := by
  obtain ⟨z,rfl,rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y he
  let a := (pullback.fst (xmap R f) (xmap R f)).pt (Scheme.ptRes _ z)
  let b := (pullback.snd (xmap R f) (xmap R f)).pt (Scheme.ptRes _ z)
  have e : (xmap R f).pt a = (xmap R f).pt b := by
    unfold a b
    rw [← pt_comp, pullback.condition, pt_comp]
  have ef := congrArg (fst Y R).pt e
  simp only [← pt_comp, xmap, map_fst] at ef
  rw [pt_comp, pt_comp] at ef
  obtain ⟨i,hi⟩ := h _ _ ef
  have u : (xmap R (g i)).pt a = b := by
    apply pt_ext
    · rwa [← pt_comp, map_fst, pt_comp]
    · have := congrArg (snd Y R).pt e
      simpa [← pt_comp, xmap] using this
  exact ⟨i, by simpa [a,b] using congrArg support u⟩

end Fiber

lemma single_mem_away (hm : Safe q m) {k : GLq q} (hk : k ∈ GLq.K q) :
    GLAd.single q k ∈ K hm.away := by
  rw [single_mem_K, hm.depth_away, ite_eq_left rfl, GLq.Kp_zero]
  exact hk

lemma specialMove_away_eq_iff [Moves] (hm : Safe q m) (x y : special q m) :
    specialMove q (Dom.one hm.away_le) x = specialMove q (Dom.one hm.away_le) y ↔
      ∃ a : GLq.K q, specialMove q (Dom.single_K m a.property) x = y := by
  constructor
  · exact Fiber.transitive_xmap _ (fun a : GLq.K q => move (Dom.single_K m a.property))
      (fun _ _ => (move_away_eq_iff hm _ _).mp)
  · rintro ⟨a,rfl⟩
    rw [← comp_apply, specialMove_comp]
    simp only [specialMove]
    rw [move_trivial' ((Dom.single_K m a.property).mul (Dom.one hm.away_le))
      (mul_mem (single_mem_away hm a.property) (one_mem _))]

lemma SS.bijective_forget [Moves] [StableLaw] (hm : Safe q m)
    (e : m ≤ n) (hd : ∀ r ≠ q, m.depth r = n.depth r) :
    Function.Bijective (move (q := q) (Dom.one e)) := by
  refine ⟨fun x y h => pt_injective ?_, move_surjective _⟩
  obtain ⟨a,_,ha⟩ := (move_forget_eq_iff e hd x.pt y.pt).mp (congrArg pt h)
  rw [← ha, ← pt_move, ss_K (hm.mono e) a.property]

lemma SS.bijective_away [Moves] [StableLaw] (hm : Safe q m) :
    Function.Bijective (move (q := q) (Dom.one hm.away_le)) :=
  SS.bijective_forget hm.away_safe hm.away_le (fun r h => by simp [hm.depth_away,h])

lemma Vol.reduce_away_bijective (hm : Safe q m) :
    Function.Bijective (reduce (R := kBar q) hm.away_le) := by
  refine ⟨fun a b h => ?_, reduce_surjective _⟩
  have := congrArg Vol.val h
  rw [val_reduce, val_reduce, show m.val / hm.away = q.val ^ m.depth q from
    Nat.div_eq_of_eq_mul_right hm.away.pos hm.away_mul.symm] at this
  exact Vol.ext ((iterateFrobenius _ q.val (m.depth q)).injective this)

lemma angle_single_smul (hm : Safe q m) {k : GLq q} (hk : k ∈ GLq.K q)
    (ε : Vol m (kBar q)) : angle m (GLAd.single q k) • ε = ε := by
  apply (Vol.reduce_away_bijective hm).injective
  rw [Vol.reduce_smul, reduce_angle, angle_Kp (single_mem_away hm hk), one_smul]

lemma Fiber.geoVol_single (hm : Safe q m) {k : GLq q} (hk : k ∈ GLq.K q)
    (x : special q m) :
    geoVol (specialMove q (Dom.single_K m hk) x) = geoVol x := by
  rw [specialMove, geoVol_move, Vol.reduce_refl, angle_single_smul hm hk]

lemma gc_volume_xmap [VolumeGC] (m) (R : Type) [CommRing R] :
    GeometricallyConnected (Fiber.xmap R (volume m)) :=
  Fiber.xmap_property @GeometricallyConnected _ _ (gc_volume _)

lemma Fiber.isConnected_geoVol {k : Type} [Field k] [IsAlgClosed k] [VolumeGC]
    (ε : Vol m k) :
    IsConnected (geoVol ⁻¹' {ε}) := by
  have := gc_volume_xmap m k
  have he : geoVol ⁻¹' {ε} = (xmap k (volume m)) ⁻¹' {ε.ofVol} := by
    ext x; simp [volume_eq, Vol.ofVol_injective.eq_iff]
  rw [he]
  exact isConnected_preimage_singleton ..

private lemma exists_ss_safe [LabelLaw] [VolumeGC] (hm : Safe q m)
    (hd : m.depth q ≠ 0) (ε : Vol m (kBar q)) :
    ∃ x : SS q m, vol x.pt = ε := by
  by_contra! hn
  let S : Set (special q m) := Fiber.geoVol ⁻¹' {ε}
  have hc : IsConnected S := Fiber.isConnected_geoVol ε
  have ho : S ⊆ ordinary q m := by
    rintro _ h ⟨x,rfl⟩
    exact hn x ((Fiber.geoVol_ofPt x.pt).symm.trans h)
  have := Subtype.connectedSpace hc
  have hl := lc_label_comp (fun x : S => x.val) continuous_subtype_val (fun x => ho x.property)
  obtain ⟨x,hx⟩ := hc.nonempty
  have := OL.nontrivial (q := q) hd
  obtain ⟨L,hL⟩ := exists_ne (label x)
  obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq (GLq.K q) (label x) L
  have he := label_move_K hm (a⁻¹) (ho hx)
  rw [inv_inv] at he
  exact hL (he.symm.trans (hl.apply_eq_of_preconnectedSpace
    ⟨_,(Fiber.geoVol_single hm (a⁻¹).property x).trans hx⟩ ⟨x,hx⟩))

lemma exists_SS [LabelLaw] [VolumeGC] (ε : Vol m (kBar q)) :
    ∃ x : SS q m, vol x.pt = ε := by
  obtain ⟨n,en,hn⟩ := Lvl.exists_ge_safe q m
  let n' := hn.setDepth (n.depth q + 1)
  have e : m ≤ n' := le_trans en ((hn.le_setDepth _).mpr (Nat.le_succ _))
  have hn' : Safe q n' := hn.setDepth_safe _
  have hd : n'.depth q ≠ 0 := (hn.depth_setDepth_self _).symm ▸ Nat.succ_ne_zero _
  obtain ⟨v,hv⟩ := Vol.reduce_surjective e ε
  obtain ⟨x,hx⟩ := exists_ss_safe hn' hd v
  refine ⟨x.move (Dom.one e), ?_⟩
  rw [SS.pt_move,vol_move,hx,hv,map_one,one_smul]

instance [LabelLaw] [VolumeGC] : Nonempty (SS q m) :=
  ((exists_SS (q := q) (m := m) (Classical.ofNonempty)).nonempty)

namespace Vol

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- Same argument as roots_ext in Model.VolDVR. -/
lemma injective_map_sq (f : R →+* S) (hf : RingHom.ker f ^ 2 = ⊥) (hn : IsUnit (n : R)) :
    Function.Injective (map (n := n) f) := by
  intro y x he
  apply Vol.ext
  have hs : (y.val - x.val) ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hf]
    exact Ideal.pow_mem_pow (by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact congrArg Vol.val he) _
  have H (i : ℕ) : y.val ^ i * x.val =
      x.val ^ i * x.val + x.val ^ i * i * (y.val - x.val) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ]
      linear_combination y.val * ih + x.val ^ i * (i : R) * hs
  apply sub_eq_zero.mp
  apply hn.mul_right_inj.mp
  specialize H n
  rw [x.pow_order, y.pow_order] at H
  simpa using H.symm

lemma etale [NeZero n] (h : IsUnit (n : R)) :
    Etale (Fiber.snd (Sp (Cyclo n)) R) := by
  rw [Etale.iff_flat_and_formallyUnramified]
  refine ⟨inferInstance, ?_, Fiber.snd_property @LocallyOfFinitePresentation _ _ inferInstance⟩
  apply FormallyUnramified.of_hom_ext
  intro A B f _ hf u v e h'
  let p : (Sp R).pt A := ⟨u ≫ Fiber.snd _ _⟩
  let x : (Sp (Cyclo n)).pt A := ⟨u ≫ Fiber.fst _ _⟩
  let y : (Sp (Cyclo n)).pt A := ⟨v ≫ Fiber.fst _ _⟩
  have he : x.map f.hom = y.map f.hom := by
    apply Scheme.pt.ext
    change Spec.map f ≫ u ≫ _ = Spec.map f ≫ v ≫ _
    rw [← Category.assoc,e,Category.assoc]
  have hh : ofPt x = ofPt y := by
    apply injective_map_sq f.hom hf (by simpa using h.map p.toRingHom)
    rw [← ofPt_map, ← ofPt_map, he]
  apply Fiber.hom_ext _ h'
  exact congrArg Scheme.pt.hom (by show x = y; rw [← pt_ofPt x,hh,pt_ofPt y])

end Vol

lemma Vol.etale_UR (hd : m.depth q = 0) :
    Etale (Fiber.snd (Sp (Cyclo m)) (UR q)) := by
  apply etale
  rw [← isUnit_map_iff (algebraMap (UR q) (kBar q)), map_natCast, isUnit_iff_ne_zero]
  exact mt (CharP.cast_eq_zero_iff (kBar q) q _).mp (Lvl.depth_eq_zero.mp hd)

lemma whole_snd_smooth [GoodLaw] (hd : m.depth q = 0) :
    Smooth (Fiber.snd (X m) (UR q)) := by
  have := Vol.etale_UR hd
  have hm : Safe q m := Lvl.safe_of_not_dvd (Lvl.depth_eq_zero.mp hd)
  have : Smooth (Fiber.xmap (UR q) (volume m)) :=
    smooth_iff_forall_smoothAt.mpr fun _ => smooth_whole hm (.inl hd)
  have he : Fiber.xmap (UR q) (volume m) ≫ Fiber.snd _ (UR q) = Fiber.snd (X m) (UR q) := by
    simp [Fiber.xmap]
  rw [← he]; infer_instance

lemma special_snd_smooth [GoodLaw] (hd : m.depth q = 0) :
    Smooth (Fiber.snd (X m) (kBar q)) :=
  MorphismProperty.of_isPullback (P := @Smooth)
    (Fiber.isPullback_bmap _ (algebraMap (UR q) (kBar q))) (whole_snd_smooth hd)

namespace Fiber

variable {k : Type} [Field k] [IsAlgClosed k]

lemma isClopen_geoVol (S : Set (Vol m k)) : IsClopen (geoVol ⁻¹' S) :=
  ⟨isOpen_compl_iff.mp (geoVol_locallyConstant Sᶜ), geoVol_locallyConstant S⟩

lemma connectedComponent_eq_geoVol [VolumeGC] (x : Fiber (X m) k) :
    connectedComponent x = geoVol ⁻¹' {geoVol x} :=
  Set.Subset.antisymm ((isClopen_geoVol _).connectedComponent_subset (show x ∈ _ from rfl))
    ((isConnected_geoVol _).isPreconnected.subset_connectedComponent rfl)

lemma isIrreducible_geoVol [VolumeGC] [Smooth (snd (X m) k)] (ε : Vol m k) :
    IsIrreducible (geoVol ⁻¹' {ε}) := by
  obtain ⟨x,hx⟩ := (isConnected_geoVol ε).nonempty
  change geoVol x = ε at hx
  rw [← hx, ← connectedComponent_eq_geoVol]
  exact irreducible_connectedComponent_of_smooth (snd _ _) _

lemma isIrreducible_special [VolumeGC] [GoodLaw] (hd : m.depth q = 0) (ε : Vol m (kBar q)) :
    IsIrreducible (geoVol ⁻¹' {ε}) :=
  have := special_snd_smooth hd
  isIrreducible_geoVol ε

lemma isIrreducible_ordinary [VolumeGC] [GoodLaw] (hd : m.depth q = 0) (ε : Vol m (kBar q)) :
    IsIrreducible (ordinary q m ∩ geoVol ⁻¹' {ε}) := by
  have he : closure (ordinary q m ∩ geoVol ⁻¹' {ε}) = geoVol ⁻¹' {ε} :=
    Set.Subset.antisymm (closure_minimal Set.inter_subset_right (isClopen_geoVol _).isClosed)
      (by rw [Set.inter_comm]; exact (dense_ordinary q m).open_subset_closure_inter (isClopen_geoVol _).isOpen)
  rw [← isIrreducible_iff_closure, he]
  exact isIrreducible_special hd _

end Fiber

lemma exists_ordinary [Model] (ε : Vol m (kBar q)) :
    ∃ x, vol x = ε ∧ ¬ isSS x := by
  have h := (dense_ordinary q m).inter_open_nonempty _
    (Fiber.geoVol_locallyConstant {ε}) (Fiber.geoVol_surjective ε)
  obtain ⟨x,h₁,h₂⟩ := Fiber.exists_ofPt_mem h
    ((Fiber.geoVol_locallyConstant _).inter (isOpen_ordinary q m)).isLocallyClosed
  exact ⟨x, (Fiber.geoVol_ofPt x).symm.trans h₁, (ofPt_mem_ordinary x).mp h₂⟩

lemma away_move_single (hm : Safe q m) {a : GLq q} (ha : a ∈ GLq.K q) :
    move (Dom.single_K m ha) ≫ move (Dom.one hm.away_le) = move (Dom.one hm.away_le) := by
  rw [move_comp_one _ hm.away_le]
  exact move_trivial' _ (single_mem_away hm ha)

lemma lift_away_label [LabelLaw] (hm : Safe q m) (L : OL q (m.depth q))
    {x : special q hm.away} (hx : x ∈ ordinary q hm.away) :
    ∃ y, specialMove q (Dom.one hm.away_le) y = x ∧ label y = L := by
  obtain ⟨y,rfl⟩ := (specialMove q (Dom.one hm.away_le)).surjective x
  rw [specialMove_mem_ordinary] at hx
  obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq (GLq.K q) (label y) L
  refine ⟨specialMove q (Dom.single_K m (a⁻¹).property) y, ?_, ?_⟩
  · rw [← comp_apply, specialMove,specialMove, ← Fiber.xmap_comp, away_move_single hm (a⁻¹).property]
  · rw [label_move_K hm _ hx, inv_inv]

lemma lift_away_lab [LabelLaw] (hm : Safe q m) (L : OL q (m.depth q))
    {x : (X hm.away).pt (kBar q)} (hx : ¬ isSS x) :
    ∃ y, (move (Dom.one hm.away_le)).pt y = x ∧ lab y = L := by
  obtain ⟨y,rfl⟩ := (move (Dom.one hm.away_le)).ac_surjective x
  rw [isSS_move] at hx
  obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq (GLq.K q) (lab y) L
  refine ⟨(move (Dom.single_K m (a⁻¹).property)).pt y, ?_, ?_⟩
  · rw [← Scheme.pt.pt_comp, away_move_single hm (a⁻¹).property]
  · rw [lab_move_K hm _ hx, inv_inv]

lemma exists_lab [LabelLaw] [Model] (hm : Safe q m)
    (ε : Vol m (kBar q)) (L : OL q (m.depth q)) :
    ∃ x, vol x = ε ∧ ¬ isSS x ∧ lab x = L := by
  obtain ⟨x,hx,ho⟩ := exists_ordinary (ε.reduce hm.away_le)
  obtain ⟨y,rfl,hy⟩ := lift_away_lab hm L ho
  rw [vol_move,map_one,one_smul] at hx
  rw [isSS_move] at ho
  exact ⟨y,(Vol.reduce_away_bijective hm).injective hx,ho,hy⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC
