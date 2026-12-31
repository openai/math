module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SatTier
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChasePath
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.HarborSoft
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Flat

/-!
# Anisotropic perturbations
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Shape Scene

variable {R : Roster} {S : Shape R} {c : ℝ}

private lemma native_add {d : S.Depths} (hd : d.Native) {s} (hs : 0 ≤ s) :
    (d + Depths.const s).Native := fun i =>
  ⟨fun j => add_pos_of_pos_of_nonneg ((hd i).pos j) hs,
    fun j => add_le_add_left ((hd i).leg j) s,by
      simp only [Pi.add_apply,Depths.const_apply,mul_add]
      exact add_le_add (hd i).cut (le_mul_of_one_le_left hs (by linarith [R.p_ge]))⟩

private lemma sameWindow {F : FieldOver R.toGround} (C : Scene S F) (h : S.Pass c) {d : S.Depths}
    (hd : d.Native) {r} (hr : 0 ≤ r) (hb : ∀ i j, c*r < d i j) :
    Window C C c d r :=
  ⟨h,hd,hb,hr,by simp [Real.exp_nonneg]⟩

private lemma sat [MatchAPI] (h : S.Pass c) : SatBounds S c where
  pos := h.pos
  perturb := by
    intro F C A _ _ _ _ _ _ x d b N hx hd z t ht
    have w := sameWindow C h (native_add hd (mul_nonneg h.pos.le hx.nonneg)) hx.nonneg
      (fun i j => lt_add_of_pos_left _ ((hd i).pos j))

    obtain ⟨p,hs,hp,e,k⟩ := Path.soft_rep hx
    rw [← e] at ht
    obtain ⟨y,r,eq⟩ := w.chase_path hs ht.crossNear
    rw [← e, ← k]
    exact ⟨y,w.harbor hs r hp,fun z => by simpa using (w.path_crossNear hs r z).near,
      eq,w.voltage hs r⟩

private lemma tier [MatchAPI] (h : S.Pass c) : SatTierBounds S c where
  pos := h.pos
  perturb := by
    intro F C A _ _ _ _ _ _ x d r hx hd hb z hz t ht
    have w := sameWindow C h hd hx.nonneg hb
    obtain ⟨y,k,e⟩ := w.chase_pathTier hx.soft hx.nonneg hz.soft ht.crossNear
    have k' := k.mono hx.nonneg
    exact ⟨y,e,w.voltage hx.soft k',w.harbor hx.soft k',fun u _ le hu =>
      ((w.mono hu.nonneg le).crossNear hu.soft ((k.mono hu.nonneg).map _) (x.attests u)
        (y.attests u)).near⟩

public theorem satTierAPI : SatTierAPI :=
  letI := matchAPI
  ⟨fun S => S.exists_pass.imp (fun _ => tier)⟩

private lemma floor {d : S.Depths} (hd : d.Native) :
    ∃ δ : ℝ, 0 < δ ∧ Depths.const δ ≤ d := by
  have h := Set.finite_range (fun q : (i : R.I) × (S.profile i).BoxIdx => d q.1 q.2)
  obtain ⟨δ,mem,le⟩ := (h.insert 1).exists_minimalFor id _ (Set.insert_nonempty ..)
  refine ⟨δ,?_,fun i j => ?_⟩
  · rcases mem with rfl|⟨⟨i,j⟩,rfl⟩
    · exact one_pos
    · exact (hd i).pos j
  · exact le_total δ (d i j) |>.elim id (le (Or.inr ⟨⟨i,j⟩, rfl⟩))

public theorem satAPI : SatAPI := by
  let := matchAPI
  refine ⟨fun S => S.exists_pass.imp (fun _ => sat),?_⟩
  intro R S F C A _ _ _ _ _ _ x d hd z t ht
  obtain ⟨c,h⟩ := S.exists_pass
  have hx : x.path.tune.Size 0 := x.tune.size_mer
  have w := sameWindow C h hd (r := 0) le_rfl (fun i j => by rw [mul_zero]; exact (hd i).pos j)
  obtain ⟨y,k,e⟩ := w.chase_path hx.soft ht.crossNear
  obtain ⟨δ,hδ,le⟩ := floor hd
  have w' := h.window (r := 0) le_rfl hδ (.refl C _)
  have t' : x.path.tune.Rendezvous y.tune (.const (δ+c*0)) 0 := by
    rw [mul_zero,add_zero]
    exact ⟨⟨fun i j => (k.kick.before i j).mono (sub_le_sub_right (le ..) _),
        fun i => (k.kick.last i).mono (sub_le_sub_right (le ..) _)⟩,k.touch⟩
  obtain ⟨b,rfl⟩ := FlatArc.of_agrees hδ (w'.agrees hx t') z

  refine ⟨b,fun u => ?_,e⟩
  have h' := (w.path_crossNear hx.soft k u).near
  rw [mul_zero,show Depths.const 0 = (0 : S.Depths) from rfl,sub_zero] at h'
  exact h'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

