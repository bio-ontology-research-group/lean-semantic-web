import Owl2Verify.SemWeb.Full.SparqlUpdate.Model

/-!
# SPARQL 1.1 Update, Appendix B: Internet media type, file extension, Macintosh file type

The media type is `application/sparql-update`; it is recommended that SPARQL Update files have the
extension `.ru` (lowercase) on all platforms and, on Macintosh HFS file systems, the file type
`TEXT`; the encoding of the language is always UTF-8.  A file description is a record of these
properties; the requirements are predicates on it.
-/

namespace Owl2Verify.SemWeb.Full.SparqlUpdate

/-- Character encodings that a description of a SPARQL Update file can name. -/
inductive Encoding where
  | utf8
  | other (name : String)
  deriving DecidableEq, Repr

/-- Description of a file or resource holding a SPARQL Update string. -/
structure UpdateFile where
  /-- Internet media type. -/
  mediaType : String
  /-- File name, with extension. -/
  fileName : String
  /-- Macintosh file type code, for files on a Macintosh HFS file system. -/
  macType : Option String
  encoding : Encoding

/-- The Internet Media Type of the SPARQL Update Language. -/
def updateMediaType : String := "application/sparql-update"

/-- Recommended extension: `.ru`, lowercase, on all platforms. -/
def recommendedExtension : String := ".ru"

/-- Recommended Macintosh file type. -/
def recommendedMacType : String := "TEXT"

/-- "The Internet Media Type ... is `application/sparql-update`." -/
def UpdateFile.hasMediaType (f : UpdateFile) : Prop := f.mediaType = updateMediaType

/-- "It is recommended that SPARQL Update files have the extension `.ru` (lowercase)." -/
def UpdateFile.hasRecommendedExtension (f : UpdateFile) : Prop :=
  f.fileName.endsWith recommendedExtension = true

/-- "It is recommended that SPARQL Update files stored on Macintosh HFS file systems be given a
file type of `TEXT`": a file that has a Macintosh file type has the type `TEXT`. -/
def UpdateFile.hasRecommendedMacType (f : UpdateFile) : Prop :=
  ∀ t, f.macType = some t → t = recommendedMacType

/-- "The encoding is always UTF-8." -/
def UpdateFile.isUtf8 (f : UpdateFile) : Prop := f.encoding = Encoding.utf8

/-- A file that follows Appendix B. -/
def UpdateFile.followsAppendixB (f : UpdateFile) : Prop :=
  f.hasMediaType ∧ f.hasRecommendedExtension ∧ f.hasRecommendedMacType ∧ f.isUtf8

def exampleFile : UpdateFile :=
  { mediaType := "application/sparql-update", fileName := "insert.ru", macType := some "TEXT",
    encoding := .utf8 }

instance (f : UpdateFile) : Decidable f.hasMediaType := by unfold UpdateFile.hasMediaType; infer_instance
instance (f : UpdateFile) : Decidable f.hasRecommendedExtension := by
  unfold UpdateFile.hasRecommendedExtension; infer_instance
instance (f : UpdateFile) : Decidable f.isUtf8 := by unfold UpdateFile.isUtf8; infer_instance

example : exampleFile.hasMediaType ∧ exampleFile.hasRecommendedExtension ∧ exampleFile.isUtf8 := by
  decide +kernel

example : exampleFile.hasRecommendedMacType := by
  intro t h; simp [exampleFile] at h; simp [recommendedMacType, h]

/-- A file named `insert.RU` does not have the recommended (lowercase) extension. -/
example : ¬ ({ exampleFile with fileName := "insert.RU" } : UpdateFile).hasRecommendedExtension := by
  decide +kernel

theorem exampleFile_followsAppendixB : exampleFile.followsAppendixB :=
  ⟨by decide +kernel, by decide +kernel,
   fun t h => by simp [exampleFile] at h; simp [recommendedMacType, h], by decide +kernel⟩

end Owl2Verify.SemWeb.Full.SparqlUpdate
