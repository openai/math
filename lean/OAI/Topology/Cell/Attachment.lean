import OAI.Topology.Cell.RadialHomeomorphism
import OAI.Topology.Cell.Split
import OAI.Topology.InvarianceOfDomain.OpenImage

/-!
A split cell can be attached along a face of a cell. Products and collars give the elementary
attachment operations for cubical decompositions.
-/

namespace OAI.Topology.Cell

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

namespace Attachment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

private def cone (E : Type)[NormedAddCommGroup E] : Set (E×ℝ) :=
 {z|0≤z.2 ∧ ‖z.1‖+z.2 ≤ 1}

private def lateralFace (E : Type)[NormedAddCommGroup E] : Set (E×ℝ) :=
 {z|0≤z.2 ∧ ‖z.1‖+z.2=1}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma fst_mem_unitBox {x : E×ℝ} (a : x ∈ cone E) : x.1 ∈ unitBox E :=
  mem_closedBall_zero_iff.mpr
     (le_trans (le_add_of_nonneg_right a.1) a.2)

private lemma isCell_lateralFace (dim : Module.finrank ℝ E = n) :
    IsCell n (lateralFace E) (boxBoundary E×ˢ{0}) := by
 let f (x : E) : E×ℝ := (x, 1-‖x‖)
 have := (IsCell.unitBox_of_finrank dim).image (f := f) (Continuous.continuousOn (by unfold f; fun_prop))
    (fun x _ y _ e => congrArg Prod.fst e)
 convert! this using 1
 · ext ⟨x, t⟩
   constructor
   · intro h; exact ⟨x, fst_mem_unitBox ⟨h.1, h.2.le⟩, Prod.ext rfl (by have l := h.2; dsimp[f] at *; linarith)⟩
   rintro ⟨y, h, e⟩
   rw [←e]; have v := mem_closedBall_zero_iff.mp h
   exact ⟨by dsimp[f];linarith, by dsimp[f];ring⟩
 · ext ⟨x, t⟩; simp [boxBoundary, f]; grind

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_interior_iff {x : E×ℝ} : x ∈ interior (cone E) ↔ 0 < x.2 ∧ ‖x.1‖+x.2 < 1 := by
 constructor
 · intro h
   have h0 : ∀ᶠ t in 𝓝 x.2, (x.1, t) ∈ cone E :=
     (Continuous.prodMk_right x.1).tendsto _
         (show cone E ∈ 𝓝 (Prod.mk x.1 x.2) from mem_interior_iff_mem_nhds.mp h)
   have h1 : x.2 ∈ interior (Icc 0 (1-‖x.1‖)) := mem_interior_iff_mem_nhds.mpr
     (h0.mono fun t a => ⟨a.1, by have v := a.2; dsimp at v; linarith⟩)
   rw[interior_Icc] at h1
   exact ⟨h1.1, by linarith [h1.2]⟩
 intro h
 rw[mem_interior_iff_mem_nhds]
 filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_gt_nhds h.1), (continuous_fst.norm.add continuous_snd).continuousAt.eventually
        (eventually_lt_nhds h.2)] with t a b using ⟨le_of_lt a, le_of_lt b⟩

private lemma isSplitCell_cone (dim : Module.finrank ℝ E = n) :
    IsSplitCell n (cone E) (unitBox E×ˢ{0}) (lateralFace E) (boxBoundary E×ˢ{0}) := by
 have c : IsClosed (cone E) := (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le (continuous_fst.norm.add continuous_snd) continuous_const)
 have e : frontier (cone E) = unitBox E×ˢ{0}∪lateralFace E := by
   ext x
   rw [c.frontier_eq, Set.mem_sdiff, mem_interior_iff]
   simp only [unitBox, cone, lateralFace, mem_closedBall_zero_iff, mem_ofPred, mem_prod, mem_union,
       mem_singleton_iff]
   grind
 have k : (cone E) ⊆ unitBox E×ˢ Icc 0 1 :=
   fun x i => ⟨fst_mem_unitBox i, i.1, (le_add_of_nonneg_left (norm_nonneg _) |>.trans i.2)⟩
 refine ⟨?_, (IsCell.unitBox_of_finrank dim).prod_singleton 0, isCell_lateralFace dim, ?_⟩
 · rw[←e]
   apply IsCell.convex (by simp [dim]) _
       (((isCompact_closedBall ..).prod isCompact_Icc).of_isClosed_subset c k)
       ⟨(0, 1/2), mem_interior_iff.mpr (by norm_num)⟩
   intro u d v f r t g h _
   constructor
   · exact add_nonneg (smul_nonneg g d.1) (smul_nonneg h f.1)
   · change ‖r•u.1+t•v.1‖+ (r•u.2+t•v.2) ≤ 1

     have p := norm_add_le (r•u.1) (t•v.1)
     rw[norm_smul_of_nonneg g, norm_smul_of_nonneg h] at p
     rw [smul_eq_mul, smul_eq_mul]
     linarith [mul_le_of_le_one_right g d.2, mul_le_of_le_one_right h f.2]
 ext; simp [boxBoundary, unitBox, lateralFace]; grind

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private lemma directions_mem_nhds {D : Set F} (d : Module.finrank ℝ F = Module.finrank ℝ E+1)
    (m : D ⊆ boxBoundary F) (u : CompactGraph (unitBox E) D)
    {s : RadialHomeomorphism.Directions F} {x : E} (v : u.rel x s.val) (l : ‖x‖ < 1) :
  ((fun a : RadialHomeomorphism.Directions F => a.val) ⁻¹' D)∈𝓝 s := by
 let A := ball (0 : E) 1×ˢ Ioi (0 : ℝ)
 let f(y : E×ℝ) : F := y.2 • u.ambientFun y.1
 have onf {y : E×ℝ} (t : y ∈ A) : ‖f y‖ = y.2 :=
    (norm_smul_of_nonneg (le_of_lt t.2) _) |>.trans (by
       rw[mem_sphere_zero_iff_norm.mp (m (u.mapsTo (ball_subset_closedBall t.1))), mul_one])
 have o : IsOpen (f '' A) := InvarianceOfDomain.isOpen_image_of_eq_dim (by simp[d])
    (continuous_snd.continuousOn.smul (u.continuousOn.comp continuous_fst.continuousOn
      (fun _ i=>ball_subset_closedBall i.1))) (by
      rintro ⟨x, t⟩ a ⟨y, r⟩ b k
      obtain rfl : t = r := (onf a).symm.trans ((congrArg Norm.norm k).trans (onf b))
      exact Prod.ext (u.injOn (ball_subset_closedBall a.1) (ball_subset_closedBall b.1)
        (smul_right_injective F (ne_of_gt a.2) k)) rfl)
    (isOpen_ball.prod isOpen_Ioi)

 apply mem_of_superset ((o.preimage continuous_subtype_val).mem_nhds (x := s) ?_)
 · rintro r ⟨y, i, k⟩
   have j : y.2 = 1 :=
     (onf i).symm.trans ((congrArg Norm.norm (show f y = r.val from k)).trans
         (RadialHomeomorphism.norm_direction _))
   rw [Set.mem_preimage]
   exact (show f y = r.val from k) ▸
     (by simpa[f, j] using u.mapsTo (ball_subset_closedBall i.1) : f y ∈ D)
 exact ⟨(x, 1), ⟨mem_ball_zero_iff.mpr l, (zero_lt_one : (0 : ℝ) <
         1)⟩, by simp [f, u.ambientFun_eq v]⟩

private lemma exists_height {D : Set F} (d : Module.finrank ℝ F = Module.finrank ℝ E+1)
    (m : D ⊆ boxBoundary F)(u : CompactGraph (unitBox E) D) :
    ∃h : RadialHomeomorphism.Directions F→ℝ, Continuous h ∧ (∀s, 0 ≤ h s ∧ h s ≤ 1) ∧
     (∀s, s.val ∉ D→h s = 0) ∧ (∀ (s : RadialHomeomorphism.Directions F) x, u.rel x s.val→h s =
         1-‖x‖) := by
 classical
 have c:IsClosed {s:RadialHomeomorphism.Directions F|s.val∈D}:= u.ran_compact.isClosed.preimage continuous_subtype_val
 refine ⟨fun s => if s.val ∈ D then 1-‖u.symm.ambientFun s.val‖ else 0,
   continuous_if ?_ ?_ continuous_const.continuousOn, ?_, by simp_all, ?_⟩
 · intro s h
   have a : s.val ∈ D := c.frontier_subset h
   obtain ⟨x, y⟩ := u.ran.mpr a
   have v : ‖x‖ = 1 := (mem_closedBall_zero_iff.mp (u.mem_dom y)).eq_or_lt.resolve_right
      (fun l => h.2 (mem_interior_iff_mem_nhds.mpr (directions_mem_nhds d m u y l)))
   simpa [u.symm.ambientFun_eq y] using sub_eq_zero.mpr v.symm
 · rw[c.closure_eq]
   exact continuousOn_const.sub (u.symm.continuousOn.comp continuous_subtype_val.continuousOn
       (fun _ => id)).norm
 · intro s; dsimp only; split_ifs with l
   · have v := mem_closedBall_zero_iff.mp (u.symm.mapsTo l)
     exact ⟨sub_nonneg.mpr v, sub_le_self _ (norm_nonneg _)⟩
   exact ⟨le_rfl, zero_le_one⟩
 exact fun s x b=>by dsimp only; rw [ite_eq_left (u.mem_ran b),u.symm.ambientFun_eq b]

private lemma attach_to_box {D J : Set F} (d : Module.finrank ℝ F = n+1)
    (m : D ⊆ boxBoundary F) (u : IsCell n D J) :
    ∃ (Z T : Set F), IsSplitCell n Z D T J ∧ unitBox F∩Z = D ∧
       IsCell (n+1) (unitBox F ∪ Z) ((boxBoundary F \ D) ∪ T) := by
 let E := ModelSpace n
 let b : CompactGraph (unitBox E) D := u.2.choose
 have rim := u.2.choose_spec
 have en:Module.finrank ℝ E=n:= by simp [E,ModelSpace]
 obtain ⟨h, c, p, r, th⟩ := exists_height (show _ by rw [d, en]) m b
 let f : E×ℝ → F := fun z => (1+z.2) • b.ambientFun z.1
 have ax {x : E}(a : x ∈ unitBox E) : ‖b.ambientFun x‖ = 1 :=
   mem_sphere_zero_iff_norm.mp (m (b.mapsTo a))
 have g (x:E): f (x,0)=b.ambientFun x:=by simp [f]
 have e {z : E×ℝ}(v : z ∈ cone E) : ‖f z‖ = 1+z.2 := by
    have t := v.1;dsimp only [f]; rw [norm_smul_of_nonneg (by positivity), ax (fst_mem_unitBox v), mul_one]
 have Dg : f '' (unitBox E×ˢ{0}) = D := by
   ext y
   constructor
   · rintro ⟨⟨x, t⟩, ⟨v, rfl⟩, rfl⟩
     rw[g];exact b.mapsTo v
   intro t
   obtain ⟨x, a⟩ := b.ran.mpr t
   exact ⟨(x, 0), ⟨b.mem_dom a, rfl⟩, (g x).trans (b.ambientFun_eq a)⟩

 have Rg : f '' (boxBoundary E×ˢ{0}) = J := by
   ext y
   constructor
   · rintro ⟨⟨x, t⟩, ⟨v, rfl⟩, rfl⟩
     rw[g];exact (rim (b.rel_ambientFun (sphere_subset_closedBall v))).mp v
   intro t
   obtain ⟨x, a⟩ := b.ran.mpr (u.1 t)
   exact ⟨(x, 0), ⟨(rim a).mpr t, rfl⟩, (g x).trans (b.ambientFun_eq a)⟩
 let Z := f '' cone E
 let T := f '' lateralFace E
 have q : IsSplitCell n Z D T J := Dg ▸ Rg ▸ (isSplitCell_cone en).image f
     ((continuous_const.add continuous_snd).continuousOn.smul
          (b.continuousOn.comp continuous_fst.continuousOn (fun _ => fst_mem_unitBox)))
     (by
      rintro ⟨x, t⟩ a ⟨y, z⟩ b' i
      obtain rfl : t = z := add_left_cancel ((e a).symm.trans ((congrArg Norm.norm i).trans (e b')))
      have t0 : 0 ≤ t := a.1
      exact Prod.ext (b.injOn (fst_mem_unitBox a) (fst_mem_unitBox b')
         (smul_right_injective F (show (1+t)≠0 by positivity) i)) rfl)

 refine ⟨Z, T, q, ?_, ?_⟩
 · apply Subset.antisymm _ (subset_inter (m.trans sphere_subset_closedBall) q.face_sub)
   rintro _ ⟨a, y, i, rfl⟩
   rw[←Dg]
   have l := mem_closedBall_zero_iff.mp a
   rw [e i] at l
   exact ⟨_, ⟨fst_mem_unitBox i, le_antisymm (by linarith) i.1⟩, rfl⟩
 have xg : RadialHomeomorphism.Height (E := F) (fun _ => 1) (fun _ => 3) :=
   ⟨continuous_const, fun _ => zero_lt_one, fun _ => by norm_num, continuous_const⟩
 have yg : RadialHomeomorphism.Height (fun s => 1+h s) (fun _ => 3) :=
   ⟨continuous_const.add c, fun s =>
     (add_pos_of_pos_of_nonneg zero_lt_one (p s).1), fun s=>by linarith [(p s).2],continuous_const⟩
 let L := RadialHomeomorphism.shift xg yg
 have hb (s : RadialHomeomorphism.Directions F)(t : ℝ)(g : 0 ≤ t) :
     t•s.val ∈ L '' unitBox F ↔ t ≤ 1+h s := by
   rw[Homeomorph.image_eq_preimage_symm, mem_preimage, mem_closedBall_zero_iff]
   unfold L; rw[RadialHomeomorphism.shift_symm, RadialHomeomorphism.norm_shift yg xg s _ g]
   simpa [RadialHomeomorphism.adjust_at_inner (1 : ℝ) (yg.pos s)
       (yg.lt s)] using ((RadialHomeomorphism.strictMono_adjust (yg.pos s) (yg.lt s) (xg.pos s)
         (xg.lt s)).le_iff_le (a := t) (b := 1+h s))

 have H (s : RadialHomeomorphism.Directions F) : L s.val = (1+h s)•s.val := by
   calc _=L ((1:ℝ)•s.val):=by rw [one_smul]
        _=_:=by unfold L; rw[RadialHomeomorphism.shift_axis _ _ _ _ zero_le_one, RadialHomeomorphism.adjust_at_inner _ (xg.pos s) (xg.lt s)]
 convert! (IsCell.unitBox_of_finrank d).image L.continuous.continuousOn L.injective.injOn using 1
 · apply Subset.antisymm
   · intro y l
     rcases l with k | ⟨x,j,rfl⟩
     · have a := mem_closedBall_zero_iff.mp k
       rcases eq_or_ne y 0 with rfl|n
       · exact ⟨_, k, RadialHomeomorphism.shift_zero ..⟩
       exact RadialHomeomorphism.norm_smul_dir n ▸ (hb (RadialHomeomorphism.dir n) ‖y‖
           (norm_nonneg _)).mpr
           (le_add_of_le_of_nonneg a (p _).1)
     let s := (⟨_, m (b.mapsTo (fst_mem_unitBox j))⟩ : RadialHomeomorphism.Directions F)
     refine (hb s (1+x.2) (add_nonneg zero_le_one j.1)).mpr ?_
     rw [th s _ (b.rel_ambientFun (fst_mem_unitBox j))]
     linarith[j.2]

   intro y l
   rcases le_or_gt ‖y‖ 1 with k|k
   · exact Or.inl (mem_closedBall_zero_iff.mpr k)
   have n : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans k)
   let s := RadialHomeomorphism.dir n
   have B : ‖y‖ ≤ 1+h s :=
     (hb s _ (norm_nonneg _)).mp (show ‖y‖•s.val ∈ _ from mem_of_eq_of_mem
         (RadialHomeomorphism.norm_smul_dir n).symm l)
   have i : s.val ∈ D := Classical.byContradiction (fun i => k.not_ge (by linarith [r s i]))
   obtain ⟨x, a⟩ := b.ran.mpr i
   rw [th s _ a] at B
   refine Or.inr ⟨(x,‖y‖-1), ⟨sub_nonneg.mpr k.le, by dsimp;linarith⟩, ?_⟩
   simp only [f, b.ambientFun_eq a, add_sub_cancel]
   exact (RadialHomeomorphism.norm_smul_dir n).symm

 apply Subset.antisymm
 · rintro y (⟨a,i⟩|⟨x,j,rfl⟩)
   · let s : RadialHomeomorphism.Directions F := ⟨y, a⟩
     exact ⟨_, a, (H s).trans (by rw [r s i, add_zero, one_smul])⟩
   let s : RadialHomeomorphism.Directions F := ⟨_, m (b.mapsTo (fst_mem_unitBox ⟨j.1, j.2.le⟩))⟩
   exact ⟨_, s.prop, (H s).trans (congrArg (· • s.val)
      (congrArg ((1:ℝ)+·) ((th s _ (b.rel_ambientFun (fst_mem_unitBox ⟨j.1,j.2.le⟩))).trans (by linarith [j.2]))))⟩
 rintro _ ⟨x, a, rfl⟩
 let s : RadialHomeomorphism.Directions F := ⟨x, a⟩
 rw [show L x = _ from H s]
 by_cases i : s.val ∈ D
 · obtain ⟨y, t⟩ := b.ran.mpr i
   exact Or.inr ⟨(y, h s), ⟨(p s).1, by dsimp;linarith [th s y t]⟩, by simp[f, b.ambientFun_eq t]⟩
 exact Or.inl (by rw [r s i, add_zero, one_smul]; exact ⟨a, i⟩)

end Attachment

theorem IsCell.attach_face {X : Type}[TopologicalSpace X][T2Space X] {U R V A C E : Set X} {n : ℕ}
   (h : IsCell (n+1) U R) (w : IsSplitCell n V A C E) (l : U ∩ V = A) (f : A ⊆ R) :
   IsCell (n+1) (U∪V) ((R\A)∪ C) := by
 let F := ModelSpace (n+1)
 let b : CompactGraph U (unitBox F) := h.2.choose.symm
 have r : b.Matches R (boxBoundary F) := h.2.choose.matches_symm h.2.choose_spec
 have a := f.trans h.1
 have m := w.face.image (b.continuousOn.mono a) (b.injOn.mono a)
 have H : b.ambientFun '' A ⊆ boxBoundary F := by
   rintro _ ⟨x, i, rfl⟩
   exact (r (b.rel_ambientFun (a i))).mp (f i)
 obtain ⟨Z, T, k, t, u⟩ := Attachment.attach_to_box (by simp [F, ModelSpace]) H m
 let d :=
   b.restrict a (H.trans sphere_subset_closedBall) (b.matches_image a) w.face.compact.isClosed
 obtain ⟨p, y, z, -⟩ := w.extend_face k d (fun _ _ e =>
    b.matches_image (w.face.1.trans a) e.1)

 have e := b.enlarges_restrict a (H.trans sphere_subset_closedBall) (b.matches_image a)
    w.face.compact.isClosed
 have g := b.agrees_compare p d e y l.le t.le
 let L := b.paste p g
 refine u.transfer (union_subset_union (sdiff_subset.trans h.1) w.swap.face_sub) L.symm
     (L.matches_symm (L.matches_union ?_ ?_))
 · have b1 :=
     (b.enlarges_left p g).trans (b.enlarges_restrict h.1 sphere_subset_closedBall r
         h.compact_boundary.isClosed)
   have b2 := (b.enlarges_left p g).trans e
   intro x y j; exact and_congr (b1.matches j) (not_congr (b2.matches j))
 exact ((b.enlarges_right p g).trans (p.enlarges_restrict w.swap.face_sub k.swap.face_sub z
      w.other.compact.isClosed)).matches

end

end OAI.Topology.Cell

namespace OAI.Topology.Cell.IsSplitCell

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open scoped unitInterval

variable {X Y Z : Type}
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [T2Space X] [T2Space Y] [T2Space Z]
 {n m k : ℕ}
 {U A C E : Set X}
 {V B D F : Set Y}
 {R G H L : Set Z}

omit [T2Space X] [T2Space Y] [T2Space Z] in

private lemma prodAssoc_image (U : Set X) (V : Set Y) (R : Set Z) :
  Homeomorph.prodAssoc X Y Z '' ((U×ˢV)×ˢR) = U×ˢ(V×ˢR) := by
 rw[Homeomorph.image_eq_preimage_symm]
 ext;exact and_assoc

omit [T2Space X] [T2Space Y] [T2Space Z] in
private lemma prodAssoc_symm_image (U : Set X) (V : Set Y) (R : Set Z) :
  (Homeomorph.prodAssoc X Y Z).symm '' (U×ˢ(V×ˢR)) = (U×ˢV)×ˢR := by
 rw[Homeomorph.image_eq_preimage_symm]
 ext;exact and_assoc.symm

omit [T2Space X] [T2Space Y] in
private lemma prodComm_image (U : Set X) (V : Set Y) :
  Homeomorph.prodComm X Y '' (U×ˢV) = V×ˢU := by
 rw[Homeomorph.image_eq_preimage_symm]
 ext;exact and_comm

lemma prod_right (p : IsSplitCell m V B D F) (w : IsCell n U A) :
    IsSplitCell (n+m) (U×ˢV) (U×ˢB)
       (A×ˢV ∪ U×ˢD) (A×ˢB ∪ U×ˢF) := by
 let i := EmbeddedArc.unitInterval
 let J : Set I := univ
 have q := prism (w.prod p.face) i
 let H := Homeomorph.prodAssoc X Y I
 have r := q.image _ H.continuous.continuousOn H.injective.injOn
 dsimp only [H] at r
 rw [union_prod, union_prod] at r
 simp only [image_union, prodAssoc_image] at r
 obtain ⟨a, e, d, g⟩ := p.exists_prism_model i
 let f := CompactGraph.refl w.compact
 have b := e.matches

 have t : f.Matches A A := fun _ _ h => (CompactGraph.ofContinuousOn_rel.mp h).2 ▸ Iff.rfl
 rw [union_left_comm, ←prod_union] at r
 let S := Set.prod_mono (show U ⊆ U from Subset.rfl) p.face_sub
 let l := f.prod a
 exact r.transfer l.symm S (union_subset (prod_mono w.1 Subset.rfl)
     (prod_mono Subset.rfl p.swap.face_sub))
   (union_subset (prod_mono w.1 p.face_sub) (prod_mono Subset.rfl (p.face.1.trans p.face_sub)))
   (l.matches_symm (f.matches_prod a f.matches_all b))
   (l.matches_symm (l.matches_union (f.matches_prod a t a.matches_all) (f.matches_prod a f.matches_all d)))
   (l.matches_symm (l.matches_union (f.matches_prod a t b) (f.matches_prod a f.matches_all g)))

lemma prod_left (p : IsSplitCell n U A C E) (w : IsCell m V B) :
   IsSplitCell (n+m) (U×ˢV) (A×ˢV)
      (U×ˢB ∪ C×ˢV) (A×ˢB ∪ E×ˢV) := by
 let f := Homeomorph.prodComm Y X
 have h := (p.prod_right w).image _ f.continuous.continuousOn f.injective.injOn
 simpa only [f, image_union, prodComm_image, add_comm m n] using h

lemma prod_faces (p : IsCell n U A) (q : IsCell m V B) (w : IsSplitCell k R G H L) :
   let O := (U×ˢB)×ˢR ∪ (U×ˢV)×ˢG
   let N := (A×ˢV)×ˢR ∪ (U×ˢV)×ˢH
   IsSplitCell (n+m+k) ((U×ˢV)×ˢR) O N (O∩N) := by
 let f := (Homeomorph.prodAssoc X Y Z).symm
 have s := ((w.swap.prod_right q).swap.prod_right p)
 have t := s.image _ f.continuous.continuousOn f.injective.injOn
 rw [←t.seam] at t
 simpa only [f, image_union, prod_union, prodAssoc_symm_image, add_assoc] using t

end

end OAI.Topology.Cell.IsSplitCell
