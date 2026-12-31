module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Adapted
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Gauge

import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Incidence

/-! # Jump tours on a full graph -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}

omit [ZeroCast A p] [PerfectRing A p] in
lemma vec_mem (φ : A →+* B) {L : Lat p n A} {v : Vec p n A} (hv : v ∈ L.sub) :
    mapVec φ v ∈ (L.map φ).sub :=
  (L.baseMap φ ⟨v,hv⟩).property

lemma pow_cancel (v : Vec p n A) (i j : ℤ) (e : i+j=0) :
    mapVec (pfrobPow A p i) (mapVec (pfrobPow A p j) v) = v := by
  ext k : 1
  simp only [mapVec_apply,← RingHom.comp_apply,← Ghost.map_comp,← pfrobPow_add,e,
    pfrobPow_zero]
  simp

lemma lift_mem (j : Fin (2*b)) {L} {v} :
    (x.liftMove j).linear v ∈ (x.lift j L).sub ↔ v ∈ L.sub := by
  rw [lift,back,liftMove,Move.linear_apply,Move.adjust_vec,Move.adjust_vec,Move.base_vec,
    shrink_def,mem_transport_iff,LinearEquiv.symm_apply_apply,gauge,mem_transport_iff,
    LinearEquiv.symm_apply_apply]
  refine ⟨fun h => ?_,vec_mem _⟩
  have := vec_mem (pfrobPow A p D) h
  rwa [pow_cancel _ _ _ (add_neg_cancel _),← Lat.map_comp,← pfrobPow_add,add_neg_cancel,
    pfrobPow_zero,Lat.map_id] at this

lemma lift_surj (x : Pair p D n A) (j : Fin (2*b)) :
    Function.Surjective (x.liftMove j).linear := by
  intro v
  obtain ⟨w,rfl⟩ := (scale ((j.val:ℤ)-b)).surjective v
  obtain ⟨w,rfl⟩ := (MatUnit.aut x.T).surjective w
  refine ⟨mapVec (pfrobPow A p D) w, ?_⟩
  rw [liftMove,Move.linear_apply,Move.adjust_vec,Move.adjust_vec,Move.base_vec,pow_cancel]
  simp

namespace Graph
variable {g : x.Graph s} {h : s.Stable} {a : s.Jump} {v w v' w' : Vec p n A}

namespace Full

lemma meet_mem (hg : g.Full) {i j} (hv : v ∈ (g.R i).sub) (hr : v ∈ (x.rail b j).sub) :
    v ∈ (g.C i j).sub := by
  induction j using Fin.induction with
  | zero => rwa [g.C_zero]
  | succ j ih =>
  have hc := ih (Lat.le_def.mp (rail_le j) hr)
  apply field_mem (d := 1)
  · have t : scale 1 v ∈ (shrinkBy 1 (g.C i j.castSucc)).sub := by
      rwa [shrink_def,mem_transport_iff,LinearEquiv.symm_apply_apply]
    exact Lat.le_def.mp (g.C_step i j).shrink_le t
  · intro K _ _ _ φ
    change _ ∈ ((g.map φ).C i j.succ).sub
    rw [(hg.mapped φ).C_succ,Lat.sub_inf,← map_rail]
    exact ⟨vec_mem φ hc, vec_mem φ hr⟩

private lemma shiftTo (hg : g.Full) (hv : v ∈ (g.R a.hi).sub)
    (h : s.Stable) (j : Fin (2*b+1)) (hj : j ≤ (h.helper a).castSucc) :
    ∃ z ∈ (g.C a.hi j).sub, z - v ∈ (g.R a.lo).sub := by
  induction j using Fin.induction with
  | zero => rw [g.C_zero]; exact ⟨v,hv,by simp⟩
  | succ j ih =>
  obtain ⟨z,hz,e⟩ := ih (j.castSucc_lt_succ.le.trans hj)
  have dz := Lat.le_def.mp (g.enter _ _) hz
  change z ∈ (x.lift j _).sub at dz
  rw [← h.go_eq a (by intro hj'; subst j; exact (not_lt.mpr hj) Fin.castSucc_lt_succ)] at dz
  change z ∈ (g.U a.lo j).sub at dz
  rw [hg] at dz
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp dz
  have m : t - v ∈ (g.R a.lo).sub := by
    rw [add_sub_assoc] at e
    exact (Submodule.add_mem_iff_right _ (Lat.le_def.mp (g.C_le_R _ _) hu)).mp e
  refine ⟨t,hg.meet_mem ?_ ht,m⟩
  exact (Submodule.sub_mem_iff_left _ hv).mp (Lat.le_def.mp (g.R_mono a.lt.le) m)

lemma link (hg : g.Full) (h : s.Stable) (a : s.Jump) (hv : v ∈ (g.R a.hi).sub) :
    ∃ w, g.Link h a v w := by
  obtain ⟨z,hz,e⟩ := hg.shiftTo hv h _ le_rfl
  obtain ⟨w,rfl⟩ := lift_surj x (h.helper a) z
  refine ⟨w,hv,?_,_,e,by simp⟩
  rw [← h.go_hi,← lift_mem (x:=x) (h.helper a)]
  exact Lat.le_def.mp (g.enter _ _) hz

lemma link_onto (hg : g.Full) (hw : w ∈ (g.R (h.perm a).hi).sub) :
    ∃ v, g.Link h a v w := by
  have dz := (lift_mem (x:=x) (h.helper a)).mpr hw
  rw [← h.go_hi] at dz
  change _ ∈ (g.U _ _).sub at dz
  rw [hg] at dz
  obtain ⟨v,hv,t,ht,e⟩ := Submodule.mem_sup.mp dz
  refine ⟨v, Lat.le_def.mp (g.C_le_R _ _) hv, hw,v,by simp,?_⟩
  rw [← e,← h.go_lo]
  apply Lat.le_def.mp (g.U_step _ _).le
  simpa

end Full

lemma lift_small (i j) : x.lift j (g.R i) ≤ x.rail b j.castSucc :=
  (lift_le (x:=x) j).mpr (g.R_le _)

lemma Link.low (l : g.Link h a v w) (hg : g.Full) (hv : v ∈ (g.R a.lo).sub) :
    w ∈ (g.R (h.perm a).lo).sub := by
  obtain ⟨-,hw,z,e,d⟩ := l
  have hz := (Submodule.sub_mem_iff_left _ hv).mp e
  have hr : z ∈ (x.rail b (h.helper a).castSucc).sub :=
    (Submodule.sub_mem_iff_left _ (Lat.le_def.mp (lift_small ..)
      ((lift_mem _).mpr hw))).mp (Lat.le_def.mp (lift_small ..) d)
  rw [← lift_mem (x:=x) (h.helper a)]
  refine (Submodule.sub_mem_iff_right _ ?_).mp d
  rw [← h.go_lo]
  exact Lat.le_def.mp (g.enter _ _) (hg.meet_mem hz hr)

lemma Link.of_low (hv : v ∈ (g.R a.lo).sub) (hw : w ∈ (g.R (h.perm a).lo).sub) :
    g.Link h a v w :=
  ⟨Lat.le_def.mp (g.R_mono a.lt.le) hv,
    Lat.le_def.mp (g.R_mono (h.perm a).lt.le) hw,
    0, Submodule.sub_mem _ (Submodule.zero_mem _) hv,
    Submodule.sub_mem _ (Submodule.zero_mem _) ((lift_mem _).mpr hw)⟩

lemma Link.add (l : g.Link h a v w) (l' : g.Link h a v' w') :
    g.Link h a (v+v') (w+w') := by
  obtain ⟨s,t,z,e,d⟩ := l
  obtain ⟨s',t',z',e',d'⟩ := l'
  refine ⟨Submodule.add_mem _ s s',Submodule.add_mem _ t t',z+z',?_,?_⟩
  · rw [add_sub_add_comm]; exact Submodule.add_mem _ e e'
  · rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ d d'


omit [ZeroCast A p] [PerfectRing A p] in
private lemma comp_w (f g : A →+* A) :
    WittVector.map (p:=p) (g.comp f) = (WittVector.map g).comp (WittVector.map f) := by
  ext; simp

lemma Link.smul (l : g.Link h a v w) (c : WittVector p A) :
    g.Link h a (c • v) (WittVector.map (pfrobPow A p D) c • w) := by
  obtain ⟨s,t,z,e,d⟩ := l
  refine ⟨Submodule.smul_mem _ _ s,Submodule.smul_mem _ _ t,c • z,?_,?_⟩
  · rw [← smul_sub]; exact Submodule.smul_mem _ _ e
  rw [LinearMap.map_smulₛₗ,← RingHom.comp_apply,← comp_w,← pfrobPow_add,
    neg_add_cancel,pfrobPow_zero,WittVector.map_id,RingHom.id_apply,← smul_sub]
  exact Submodule.smul_mem _ _ d

variable {r : ℕ}

def dest (h : s.Stable) (r : ℕ) (a : s.Jump) : s.Jump :=
  (h.perm ^ r) a

lemma dest_zero : dest h 0 a = a := by simp [dest]
lemma dest_succ : dest h (r+1) a = dest h r (h.perm a) := by rw [dest,pow_succ]; rfl

lemma dest_turns : dest h s.turns a = a := by
  classical
  rw [dest,Sig.turns,← Fintype.card_perm,pow_card_eq_one]
  rfl

lemma Full.tour (hg : g.Full) (h : s.Stable) (r : ℕ) (a) (hv : v ∈ (g.R a.hi).sub) :
    ∃ w, g.Tour h r a v w := by
  induction r generalizing a v with
  | zero => exact ⟨v, hv,by simp⟩
  | succ r ih =>
    obtain ⟨y,l⟩ := hg.link h a hv
    obtain ⟨w,t⟩ := ih _ l.2.1
    exact ⟨w,y,l,t⟩

namespace Tour
lemma src (t : g.Tour h r a v w) : v ∈ (g.R a.hi).sub := by
  cases r with
  | zero => exact t.1
  | succ _ =>
    obtain ⟨_,l,_⟩ := t
    exact l.1

lemma tgt (t : g.Tour h r a v w) : w ∈ (g.R (dest h r a).hi).sub := by
  induction r generalizing a v with
  | zero =>
    rw [dest_zero]
    exact (Submodule.sub_mem_iff_left _ t.1).mp (Lat.le_def.mp (g.R_mono a.lt.le) t.2)
  | succ _ ih =>
    rw [dest_succ]
    obtain ⟨_,_,t⟩ := t
    exact ih t

lemma onto (hg : g.Full) (hw : w ∈ (g.R (dest h r a).hi).sub) :
    ∃ v, g.Tour h r a v w := by
  induction r generalizing a with
  | zero =>
    rw [dest_zero] at hw
    exact ⟨w,hw,by simp⟩
  | succ r ih =>
    rw [dest_succ] at hw
    obtain ⟨y,t⟩ := ih hw
    obtain ⟨v,l⟩ := hg.link_onto t.src
    exact ⟨v,y,l,t⟩


lemma low (t : g.Tour h r a v w) (hg : g.Full) (hv : v ∈ (g.R a.lo).sub) :
    w ∈ (g.R (dest h r a).lo).sub := by
  induction r generalizing a v with
  | zero => rw [dest_zero]; exact (Submodule.sub_mem_iff_left _ hv).mp t.2
  | succ r ih =>
    rw [dest_succ]
    obtain ⟨y,l,t⟩ := t
    exact ih t (l.low hg hv)

lemma of_low (hv : v ∈ (g.R a.lo).sub) (hw : w ∈ (g.R (dest h r a).lo).sub) :
    g.Tour h r a v w := by
  induction r generalizing a v with
  | zero =>
    rw [dest_zero] at hw
    exact ⟨Lat.le_def.mp (g.R_mono a.lt.le) hv, Submodule.sub_mem _ hw hv⟩
  | succ r ih =>
    rw [dest_succ] at hw
    exact ⟨0,Link.of_low hv (Submodule.zero_mem _), ih (Submodule.zero_mem _) hw⟩

lemma zero (g : x.Graph s) (h : s.Stable) (r) (a) : g.Tour h r a 0 0 :=
  of_low (Submodule.zero_mem _) (Submodule.zero_mem _)

lemma add (t : g.Tour h r a v w) (t' : g.Tour h r a v' w') :
    g.Tour h r a (v+v') (w+w') := by
  induction r generalizing a v v' with
  | zero =>
    refine ⟨Submodule.add_mem _ t.1 t'.1,?_⟩
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ t.2 t'.2
  | succ r ih =>
    obtain ⟨y,l,t⟩ := t
    obtain ⟨y',l',t'⟩ := t'
    exact ⟨_, l.add l', ih t t'⟩

lemma smul (t : g.Tour h r a v w) (c : WittVector p A) :
    g.Tour h r a (c • v) (WittVector.map (pfrobPow A p (D * r : ℕ)) c • w) := by
  induction r generalizing a v c with
  | zero =>
    rw [mul_zero,Nat.cast_zero,pfrobPow_zero,WittVector.map_id,RingHom.id_apply]
    refine ⟨Submodule.smul_mem _ _ t.1, ?_⟩
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ t.2
  | succ r ih =>
    obtain ⟨y,l,t⟩ := t
    rw [Nat.mul_succ,Nat.cast_add,pfrobPow_add,comp_w]
    exact ⟨_,l.smul c,ih t _⟩

lemma neg (t : g.Tour h r a v w) : g.Tour h r a (-v) (-w) := by
  simpa using t.smul (-1)

lemma sub (t : g.Tour h r a v w) (t' : g.Tour h r a v' w') :
    g.Tour h r a (v-v') (w-w') := by
  simpa [sub_eq_add_neg] using t.add t'.neg

lemma congr (t : g.Tour h r a v w)
    (hv : v' - v ∈ (g.R a.lo).sub) (hw : w' - w ∈ (g.R (dest h r a).lo).sub) :
    g.Tour h r a v' w' := by
  simpa using (of_low hv hw).add t

end Tour

omit [ZeroCast A p] [PerfectRing A p] [ZeroCast B p] [PerfectRing B p] in
private lemma aut_mapVec (φ : A →+* B) (c : MatUnit n (Ghost p A)) (v : Vec p n A) :
    MatUnit.aut (MatUnit.map (Ghost.map φ) c) (mapVec φ v) = mapVec φ (MatUnit.aut c v) :=
  MatUnit.aut_map ..

lemma lift_mapVec (x : Pair p D n A) (φ : A →+* B) (j : Fin (2*b)) (v) :
    ((x.map φ).liftMove j).linear (mapVec φ v) = mapVec φ ((x.liftMove j).linear v) := by
  have e (i) : mapVec (pfrobPow B p i) (mapVec φ v) = mapVec φ (mapVec (pfrobPow A p i) v) := by
    ext k : 1
    simp only [mapVec_apply,← RingHom.comp_apply,← Ghost.map_comp]
    rw [show φ.comp _ = (pfrobPow B p i).comp φ from RingHom.ext (map_pfrobPow (p:=p) (i:=i) (f:=φ))]
  simp only [liftMove,Move.linear_apply,Move.adjust_vec,Move.base_vec,Pair.map,e,
    aut_mapVec,mapVec_scale]

lemma Link.map (l : g.Link h a v w) (φ : A →+* B) :
    (g.map φ).Link h a (mapVec φ v) (mapVec φ w) := by
  obtain ⟨s,t,z,e,d⟩ := l
  refine ⟨vec_mem _ s,vec_mem _ t,mapVec φ z,?_,?_⟩
  · rw [← _root_.map_sub]
    exact vec_mem _ e

  · change _ ∈ ((x.map φ).lift _ ((g.R _).map φ)).sub
    rw [lift_mapVec,← _root_.map_sub,← map_lift]
    exact vec_mem _ d

lemma Tour.map (t : g.Tour h r a v w) (φ : A →+* B) :
    (g.map φ).Tour h r a (mapVec φ v) (mapVec φ w) := by
  induction r generalizing a v with
  | zero => exact ⟨vec_mem _ t.1, by rw [← _root_.map_sub]; exact vec_mem _ t.2⟩
  | succ r ih =>
    obtain ⟨y,l,t⟩ := t
    exact ⟨_,l.map φ,ih t⟩

variable {y : Pair p D n A} {c : MatUnit n (Ghost p A)}

private lemma residual (f : x.Arrow y c) (j : Fin (2*b)) (hw : w ∈ x.M.sub) :
    MatUnit.aut c ((x.liftMove j).linear w) - (y.liftMove j).linear (MatUnit.aut c w) ∈
      (y.rail b j.succ).sub := by
  let u := MatUnit.aut x.T (mapVec (pfrobPow A p (-(D:ℤ))) w)
  have hu : u ∈ x.N.sub := (gauge_pre rfl).mpr (vec_mem _ hw)
  have e : MatUnit.aut y.T (mapVec (pfrobPow A p (-(D:ℤ))) (MatUnit.aut c w)) =
      MatUnit.aut (x.backGauge y c) u := by
    rw [← aut_mapVec,backGauge,map_mul,map_mul,map_inv]
    simp [u]
  rw [← lift_floor,lift,back_shrink]
  simp only [liftMove,Move.linear_apply,Move.adjust_vec,Move.base_vec,e]

  rw [scale_apply,map_smul,← scale_apply,← _root_.map_sub,
    shrink_def,mem_transport_iff,LinearEquiv.symm_apply_apply]
  exact f.congrN _ hu

lemma Link.arrow (l : g.Link h a v w) (f : x.Arrow y c) :
    (f.moveGraph g).Link h a (MatUnit.aut c v) (MatUnit.aut c w) := by
  obtain ⟨s,t,z,e,d⟩ := l
  refine ⟨(gauge_pre rfl).mpr s,(gauge_pre rfl).mpr t,MatUnit.aut c z,
    by rw [← _root_.map_sub]; exact (gauge_pre rfl).mpr e,?_⟩
  rw [← h.go_lo] at d ⊢
  rw [← sub_add_sub_cancel _ (MatUnit.aut c ((x.liftMove (h.helper a)).linear w))]
  apply Submodule.add_mem
  · rw [← _root_.map_sub]
    exact (gauge_pre (f.gauge_U g a.lo (h.helper a))).mpr d
  · exact Lat.le_def.mp ((f.moveGraph g).U_step _ _).le
      (residual f _ (Lat.le_def.mp (g.R_le _) t))

lemma Tour.arrow (t : g.Tour h r a v w) (f : x.Arrow y c) :
    (f.moveGraph g).Tour h r a (MatUnit.aut c v) (MatUnit.aut c w) := by
  induction r generalizing a v with
  | zero =>
    refine ⟨(gauge_pre rfl).mpr t.1,?_⟩
    rw [← _root_.map_sub]
    exact (gauge_pre rfl).mpr t.2
  | succ r ih =>
    obtain ⟨_,l,t⟩ := t
    exact ⟨_,l.arrow f,ih t⟩

lemma low_field (g : x.Graph s) (hv : v ∈ x.M.sub) (i)
    (hf : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      mapVec φ v ∈ ((g.map φ).R i).sub) : v ∈ (g.R i).sub :=
  field_mem (d:=1)
    (Lat.le_def.mp (g.le_R _) (by
      rw [shrink_def,mem_transport_iff]
      simpa only [Nat.cast_one,LinearEquiv.symm_apply_apply] using hv))
    hf

lemma Tour.of_field (hg : g.Full) (hv : v ∈ x.M.sub) (hw : w ∈ x.M.sub)
    (hf : ∀ {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p] (φ : A →+* K),
      (g.map φ).Tour h r a (mapVec φ v) (mapVec φ w)) : g.Tour h r a v w := by
  obtain ⟨u,t⟩ := hg.tour h r a (g.low_field hv _ (fun φ => (hf φ).src))
  refine t.congr (by simp) (g.low_field (Submodule.sub_mem _ hw
    (Lat.le_def.mp (g.R_le _) t.tgt)) _ ?_)
  intro K _ _ _ φ
  rw [_root_.map_sub]
  exact ((hf φ).sub (t.map φ)).low (hg.mapped φ) (by simp)

end Graph
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
