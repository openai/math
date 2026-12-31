module

public import OAI.NumberTheory.Langlands.GM.SongSpring
public import OAI.NumberTheory.Langlands.GM.SongChar
public import OAI.NumberTheory.Langlands.GM.SledOver
public import OAI.NumberTheory.Langlands.GM.SnowCap

/-!
# Character descent for stable group with models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


lemma paint_in_field (hc : HasCut G)
    {D : Subfield ℂ} {f : Aˣ → ℂ} (p : Palette G f) {W : FRep ℂ G}
    (hf : ∀ g : G, f g.val = W.char g) (hm : Model D W)
    {g} (hg : g ∈ G) (ho : Over D g) {w} (hw : w ∈ p.s) :
    p.paint w g ∈ D := by
  apply mem_of_fix
  intro σ hσ
  apply sub_eq_zero.mp
  refine wt_coeff_zero_scalar p.s (fun w => σ (p.paint w g) - p.paint w g) ?_ w hw
  intro t
  let u : Tor G := {
    toFun := fun w => σ.symm (t w)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := fun _ _ => by rw [AddChar.map_add_eq_mul,map_mul] }
  have ue (w) : σ (u w) = t w := σ.apply_symm_apply _
  have e : glCongr σ (torPoint u) = torPoint t := by
    apply Units.ext
    rw [coe_glCongr,val_torPoint,val_torPoint]
    ext i j
    by_cases h : i = j <;> simp [h,ue]
  have eq : σ (f (torPoint u * g)) = f (torPoint t * g) := by
    let y (v : Tor G) : G := ⟨torPoint v * g, G.mul_mem (hc.tor_mem v) hg⟩
    change σ (f (y u).val) = f (y t).val
    rw [hf,hf]
    apply hm.char hσ
    change glCongr σ (_ * _) = _ * _
    rw [map_mul,e,hσ.gl ho]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [p.sum _ _ hg,p.sum _ _ hg,map_sum] at eq
  simp only [map_mul,ue] at eq
  exact sub_eq_zero.mpr eq

theorem lift_over (c : Crown G) {D : Subfield ℂ} (hg : Stable D G)
    (hm : ∀ W : FRep ℂ G, W.Algebraic → Model D W)
    {B : Subgroup Aˣ} (meet : Meets G B) (fin : Finite B)
    (over : ∀ a ∈ B, Over D a)
    (x : G) (gen : idComp ℂ G ⊔ Subgroup.zpowers x.val = G)
    (hx : ∀ W : FRep ℂ G, W.Algebraic → W.char x ∈ D) :
    ∃ y : G, Over D y.val ∧ ∀ W : FRep ℂ G, W.Algebraic → W.char x = W.char y := by
  obtain ⟨a,ha,hxa⟩ := meet.hit _ x.property
  have crest' := meet.le_crest ha
  obtain ⟨θ,hθ⟩ := steady_of_peak c.diadem crest'.1 crest'.2
  have fa : IsOfFinOrder a := B.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨a,ha⟩ : B))
  obtain ⟨l,hl⟩ := wheel_exists c.diadem hθ fa
  obtain ⟨p,hp⟩ := sled_over c.diadem hg
  let s : Station G := ⟨a,θ,hθ,p,l,hl⟩
  have agen : idComp ℂ G ⊔ Subgroup.zpowers a = G := by
    apply le_antisymm (sup_le idComp_le (Subgroup.zpowers_le.mpr crest'.1))
    refine gen.ge.trans (sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_))
    rw [← inv_mul_cancel_right x.val a]
    exact Subgroup.mul_mem _ ((le_sup_left (a := idComp ℂ G)) hxa)
      ((le_sup_right (b := Subgroup.zpowers a)) (Subgroup.mem_zpowers a))
  have springs : s.Springs x.val D := by
    apply Station.springs_of_song (s := s) c agen
    intro K _ _ u U hU
    obtain ⟨W,hw,hf⟩ := u.song_char hU
    refine ⟨cyclic_char W hf, by rw [hf]; exact hx W hw, fun v hv => ?_⟩
    exact paint_in_field c.diadem.cut (u.lyrics U G) hf (hm W hw)
      (G.mul_mem (idComp_le (sled_mem p l 1)) crest'.1)
      ((hp l 1 (fun _ => D.one_mem)).mul (over a ha)) hv
  obtain ⟨r,rt,rz,hr⟩ := Station.launch (s := s) c ⟨x.property,hxa⟩ springs
  let y : G := ⟨_, (s.band c.diadem.cut r).mem⟩
  have ht : Over D (torPoint r.1) := (over_tor _).mpr (fun _ => rt _)
  refine ⟨y, ht.mul ((hp l _ rz).mul (over a ha)), ?_⟩
  intro W hw
  obtain ⟨f,hf,h⟩ := char_extend W hw
  exact (h x).symm.trans ((hr f hf (cyclic_char W h)).trans (h y))
