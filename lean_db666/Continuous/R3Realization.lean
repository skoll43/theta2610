import R3Simultaneous

/-!
# Geometric realization of the free triangle move

Only relative Schönflies is an input to this module. We choose a finite
chart of the original drawing, then find new cut intervals from the
compressed template. The construction works in either direction and
does not use the potential or a SAT assumption.
-/

namespace Db666.R3

open D2Geometry SphereReduction Theta2610Encoder KSignedSum

variable {U : Drawing} {A : Chart U} {t : Triple} {P : Pattern}

theorem site_of_free (sf : RelativeSchoenflies) (pole : Oriented A) (ht : t.Valid)
    (free : Free (read A) t) : ∃ B : Chart U,
      Oriented B ∧ Matches (read A) (read B) ∧ Nonempty (Site t B) := by
  obtain ⟨B,N,first,same,al⟩ := aligned_of_free sf pole ht free
  obtain ⟨L⟩ := al true
  exact ⟨B,first,same,L.site sf (same.free ht free)⟩

theorem patch_of_free (sf : RelativeSchoenflies) (pole : Oriented A) (ht : t.Valid)
    (free : Free (read A) t) :
    ∃ B : Chart U, Oriented B ∧ Matches (read A) (read B) ∧
      ∃ V : Drawing, ∃ C : Chart V, Nonempty (Patch t B C) := by
  obtain ⟨B,first,same,⟨W⟩⟩ := site_of_free sf pole ht free
  exact ⟨B,first,same,W.patch ht⟩

theorem patches_of_schoenflies (sf : RelativeSchoenflies) : PatchExists := by
  intro U A pole t ht free _ _ _ _
  exact ⟨U,patch_of_free sf pole ht free⟩

theorem redraw_of_free (sf : RelativeSchoenflies) (pole : Oriented A) (ht : t.Valid)
    (free : Free (read A) t) : ∃ V : Drawing, ∃ C : Chart V, Redrawn t A C := by
  obtain ⟨_,first,same,V,C,⟨patch⟩⟩ := patch_of_free sf pole ht free
  exact ⟨V,C,(patch.redrawn first).transfer same⟩

theorem move_of_schoenflies (sf : RelativeSchoenflies) : LocalMove := by
  intro U A pole t ht free _
  exact redraw_of_free sf pole ht free

theorem Drawn.flip_free (h : Drawn P) (sf : RelativeSchoenflies)
    (ht : t.Valid) (free : Free P t) : Drawn (flip P t ht) := by
  obtain ⟨U,A,pole,m⟩ := h
  obtain ⟨V,C,r⟩ := redraw_of_free sf pole ht (m.free ht free)
  refine ⟨V,C,r.pole,matches_iff.mpr ?_⟩
  have eq := (m.flip_match ht free).primary.trans (r.matches ht (m.free ht free)).primary
  exact fun i _ => (congrFun eq i).symm

theorem Minimum.normal_of_drawn (mn : Minimum P) (sf : RelativeSchoenflies)
    (h : Drawn P) : Normal P := by
  rw [normal_iff_sink]
  rintro ⟨_,t,ht,free,bad,rfl⟩
  exact mn.no_step (Q := flip P t ht) ⟨t,ht,free,bad,rfl⟩ (h.flip_free sf ht free)

theorem no_isolated_of_schoenflies (sf : RelativeSchoenflies) (s : SgnVec) :
    ¬ IsolatedObstruction s := by
  rintro ⟨U,A,pole,_,mn,t,ht,free,bad,_⟩
  have normal := mn.normal_of_drawn sf ⟨U,A,pole,Matches.refl _⟩
  exact Bool.noConfusion (bad.symm.trans (normal t ht free))

end Db666.R3
